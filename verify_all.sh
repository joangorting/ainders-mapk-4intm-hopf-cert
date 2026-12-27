#!/usr/bin/env bash
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
#
# Complete read-only clean-room verification pipeline:
#   0. Pre-run MANIFEST.sha256 LF-only framing, lexical normpath symlink rejection,
#      exact regular-file & directory inventory (rejects unexpected empty directories),
#      strict file/dir permission check (rejects world-writable/special modes),
#      strict decimal < 10,000,000-byte size check, optional EXPECTED_MANIFEST_SHA256
#      anchor (rejects blank/malformed values), and direct Python O_NONBLOCK|O_NOFOLLOW
#      SHA-256 verification (rejects FIFOs)
#   1. Layer 1: Pure Zero-Mathlib Lean 4.36.0 across 3 independent proof kernels in 4 runs
#               (lake --wfail build, leanchecker --fresh, nanoda_bin, con-ron --verified)
#   2. Layer 2: Zero-float exact verifiers (empty stderr, zero floats, zero asserts):
#               (a) Secondary pure Python stdlib verifier (25 rational Jacobian checks,
#                   3-prime 61-bit modular evaluation cross-checks across raw + 4 cones,
#                   exact N4 H2/H3/H4/K4 counts 4/7/9/10, 184/25,392 exact slices + 2,658 AM-GM trinomials)
#                   == archived python_exact_summary.json
#               (b) Primary standalone C++17 verifier:
#                   -O3 --mode fast == ASan/UBSan --mode fast == cpp17_fast_summary.json
#                   -O3 --mode full (raw 322,804,090 monomials + all 4 cones, 25,392 slices) == cpp17_full_summary.json
#               (c) Bit-exact SHA-256 & N4-slice-count cross-check across Python and C++17 (a6_tilde,
#                   H2..K4 N4 counts 4/7/9/10, all 2,658 AM-GM trinomials, all 40 N4 slices,
#                   all 64 touched slices, and all 80 low-reversibility spot slices)
#   3. Layer 3: Adversarial tamper, manifest security, and deep text/PDF hygiene suite
#   4. Layer 4: 2/2 bit-exact deterministic Tectonic PDF reproducibility & 0-warning check
#   5. Post-run MANIFEST.sha256 inventory, O_NONBLOCK|O_NOFOLLOW hash, & INIT==FINAL continuity
set -euo pipefail
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-2}"
export PYTHONDONTWRITEBYTECODE=1

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
if [ -n "${PYTHON_BIN:-}" ] && [ -x "$PYTHON_BIN" ]; then
  PY="$PYTHON_BIN"
elif [ -x "$HOME/.local/bin/python3" ]; then
  PY="$HOME/.local/bin/python3"
else
  PY="python3"
fi

resolve_tectonic() {
  if [ -n "${TECTONIC_BIN:-}" ] && [ -x "$TECTONIC_BIN" ]; then
    echo "$TECTONIC_BIN"
    return 0
  fi
  if command -v tectonic >/dev/null 2>&1; then
    command -v tectonic
    return 0
  fi
  if [ -x "$HOME/.local/bin/tectonic" ]; then
    echo "$HOME/.local/bin/tectonic"
    return 0
  fi
  echo "ERROR: Could not locate tectonic binary." >&2
  exit 1
}

resolve_cxx() {
  if [ -n "${CXX_BIN:-}" ] && [ -x "$CXX_BIN" ]; then
    echo "$CXX_BIN"
    return 0
  fi
  if command -v clang++ >/dev/null 2>&1; then
    command -v clang++
    return 0
  fi
  if command -v g++ >/dev/null 2>&1; then
    command -v g++
    return 0
  fi
  echo "ERROR: Could not locate C++17 compiler (clang++ or g++)." >&2
  exit 1
}

sha256_regular_file() {
  local target_file="$1"
  "$PY" -O -B - "$target_file" << 'PYEOF'
import hashlib, os, stat, sys
p = sys.argv[1]
lst = os.lstat(p)
if not stat.S_ISREG(lst.st_mode) or stat.S_ISLNK(lst.st_mode):
    raise RuntimeError(f"Not a regular non-symlink file: {p}")
flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
fd = os.open(p, flags)
try:
    st = os.fstat(fd)
    if not stat.S_ISREG(st.st_mode):
        raise RuntimeError(f"Opened fd is not a regular file: {p}")
    h = hashlib.sha256()
    while True:
        chunk = os.read(fd, 65536)
        if not chunk:
            break
        h.update(chunk)
finally:
    os.close(fd)
print(h.hexdigest())
PYEOF
}

verify_manifest_and_inventory() {
  local target_root="$1"

  "$PY" -O -B - "$target_root" << 'PYEOF'
import hashlib, os, pathlib, re, stat, sys

def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)

def check_safe_mode(st_mode, path_obj, is_dir):
    perm = stat.S_IMODE(st_mode)
    require((perm & 0o7002) == 0,
            f"Unsafe world-writable or special mode ({oct(perm)}) on {path_obj}")
    if is_dir:
        require((perm & 0o500) == 0o500,
                f"Directory lacks owner read/traverse bits ({oct(perm)}): {path_obj}")
    else:
        require((perm & 0o400) == 0o400,
                f"File lacks owner read bit ({oct(perm)}): {path_obj}")

def read_regular_file_bytes(path_obj):
    lst = os.lstat(path_obj)
    require(stat.S_ISREG(lst.st_mode) and not stat.S_ISLNK(lst.st_mode),
            f"Target is not a regular non-symlink file: {path_obj}")
    check_safe_mode(lst.st_mode, path_obj, is_dir=False)
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    fd = os.open(str(path_obj), flags)
    try:
        st = os.fstat(fd)
        require(stat.S_ISREG(st.st_mode), f"Opened fd is not a regular file: {path_obj}")
        chunks = []
        while True:
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            chunks.append(chunk)
        return b"".join(chunks), st.st_size
    finally:
        os.close(fd)

raw_arg = sys.argv[1]
lexical_root = os.path.normpath(os.path.abspath(raw_arg))
rst = os.lstat(lexical_root)
require(stat.S_ISDIR(rst.st_mode) and not stat.S_ISLNK(rst.st_mode),
        f"Target root is not a real non-symlink directory: {lexical_root}")
check_safe_mode(rst.st_mode, lexical_root, is_dir=True)
root = pathlib.Path(lexical_root)

manifest_path = root / "MANIFEST.sha256"
manifest_bytes, manifest_size = read_regular_file_bytes(manifest_path)

manifest_sha = hashlib.sha256(manifest_bytes).hexdigest()
anchor_env = os.environ.get("EXPECTED_MANIFEST_SHA256")
if anchor_env is not None:
    require(
        re.fullmatch(r"[0-9a-f]{64}", anchor_env) is not None,
        f"Malformed EXPECTED_MANIFEST_SHA256 (must be exactly 64 lowercase hex chars when set): {anchor_env!r}",
    )
    require(
        manifest_sha == anchor_env,
        f"MANIFEST.sha256 anchor mismatch: got {manifest_sha} expected {anchor_env}",
    )
    anchored_str = "yes"
else:
    anchored_str = "no"

require(len(manifest_bytes) > 0, "Empty MANIFEST.sha256")
require(b"\r" not in manifest_bytes, "Non-LF CR character forbidden in MANIFEST.sha256")
require(manifest_bytes.endswith(b"\n"), "MANIFEST.sha256 must be LF-terminated")

manifest_text = manifest_bytes.decode("utf-8")
FORBIDDEN_SEPS = ("\x0b", "\x0c", "\x1c", "\x1d", "\x1e", "\x85", "\u2028", "\u2029")
for sep in FORBIDDEN_SEPS:
    require(sep not in manifest_text, f"Non-LF line separator {sep!r} forbidden in MANIFEST.sha256")

raw_lines = manifest_text[:-1].split("\n")
require(len(raw_lines) > 0, "Empty MANIFEST.sha256")

line_pat = re.compile(r"^([0-9a-f]{64})  ([^\x00-\x1f\x7f]+)$")
listed = []
expected_digests = {}
expected_dirs = set()
for idx, ln in enumerate(raw_lines, 1):
    require(len(ln) > 0, f"Blank line forbidden in MANIFEST.sha256 at line {idx}")
    m = line_pat.match(ln)
    require(m is not None, f"Malformed MANIFEST.sha256 line {idx}: {ln!r}")
    digest_hex, rel = m.group(1), m.group(2)
    require(not rel.startswith("/") and not rel.endswith("/") and "//" not in rel,
            f"Unsafe path in MANIFEST.sha256 line {idx}: {rel!r}")
    require(rel != "-", f"Forbidden dash relative path '-' in MANIFEST.sha256 line {idx}")
    parts = pathlib.PurePosixPath(rel).parts
    require(len(parts) > 0, f"Empty path components in MANIFEST.sha256 line {idx}")
    for comp in parts:
        require(comp not in (".", "..", "-") and not comp.startswith("-"),
                f"Unsafe path component {comp!r} in MANIFEST.sha256 line {idx}: {rel!r}")
    require(rel != "MANIFEST.sha256", "MANIFEST.sha256 must not list itself")
    listed.append(rel)
    require(rel not in expected_digests, f"Duplicate file entry in MANIFEST.sha256: {rel!r}")
    expected_digests[rel] = digest_hex
    for k in range(1, len(parts)):
        expected_dirs.add("/".join(parts[:k]))

require(listed == sorted(listed), "MANIFEST.sha256 entries are not canonically sorted")

def on_walk_error(err):
    raise RuntimeError(f"Filesystem traversal error during manifest verification: {err}")

actual = []
actual_dirs = set()
total_bytes = manifest_size
for dirpath, dirnames, filenames in os.walk(root, onerror=on_walk_error, followlinks=False):
    dp = pathlib.Path(dirpath)
    for dname in list(dirnames):
        full_d = dp / dname
        dst = os.lstat(full_d)
        require(stat.S_ISDIR(dst.st_mode) and not stat.S_ISLNK(dst.st_mode),
                f"Forbidden non-directory or symlink directory in release bundle: {full_d}")
        check_safe_mode(dst.st_mode, full_d, is_dir=True)
        actual_dirs.add(full_d.relative_to(root).as_posix())
    for fname in filenames:
        full_f = dp / fname
        fst = os.lstat(full_f)
        require(stat.S_ISREG(fst.st_mode) and not stat.S_ISLNK(fst.st_mode),
                f"Forbidden symlink or non-regular file in release bundle: {full_f}")
        check_safe_mode(fst.st_mode, full_f, is_dir=False)
        rel = full_f.relative_to(root).as_posix()
        if rel == "MANIFEST.sha256":
            continue
        actual.append(rel)
        total_bytes += fst.st_size

require(total_bytes < 10_000_000,
        f"Release bundle exceeds strict decimal 10,000,000-byte limit: {total_bytes} bytes")

unexpected_dirs = sorted(actual_dirs - expected_dirs)
require(not unexpected_dirs, f"Unexpected empty or unlisted directory(ies) in release bundle: {unexpected_dirs}")

actual.sort()
nested_sha = [
    rel for rel in actual
    if rel.lower().endswith(".sha256") or pathlib.Path(rel).name.lower().startswith("manifest")
]
require(not nested_sha, f"Unexpected nested SHA/manifest file(s): {nested_sha}")
require(listed == actual,
        f"MANIFEST.sha256 inventory mismatch: unlisted={sorted(set(actual) - set(listed))}, "
        f"missing={sorted(set(listed) - set(actual))}")

mismatches = []
for rel in listed:
    full_f = root / rel
    raw, _ = read_regular_file_bytes(full_f)
    got = hashlib.sha256(raw).hexdigest()
    exp = expected_digests[rel]
    if got != exp:
        print(f"{rel}: FAILED", file=sys.stderr)
        mismatches.append((rel, exp, got))
require(not mismatches, f"SHA-256 verification FAILED for {len(mismatches)} file(s): {[x[0] for x in mismatches]}")

print(f"MANIFEST_EXACT_INVENTORY_OK: {len(actual)}/{len(actual)} regular files, {len(actual_dirs)} dirs, {total_bytes} bytes (< 10,000,000), anchored={anchored_str}, 0 unlisted, 0 empty dirs, 0 unsafe modes, 0 duplicates, 0 symlinks, 0 FIFOs, 0 nested manifests")
PYEOF
}

verify_receipts_cross_check() {
  local py_json="$1"
  local cpp_fast_json="$2"
  local cpp_full_json="$3"
  "$PY" -O -B - "$py_json" "$cpp_fast_json" "$cpp_full_json" << 'PYEOF'
import json, sys

def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)

py = json.load(open(sys.argv[1], encoding="utf-8"))
cf = json.load(open(sys.argv[2], encoding="utf-8"))
cfull = json.load(open(sys.argv[3], encoding="utf-8"))

for label, rec in (("python", py), ("cpp_fast", cf), ("cpp_full", cfull)):
    require(rec.get("certified") is True, f"Receipt {label} certified flag is not True")
    inv = rec.get("invariants", {})
    for ik in ("NE_zero", "WN_zero", "E_nonneg", "involution_equivariant"):
        require(inv.get(ik) is True, f"Receipt {label} invariant {ik} is not True")

jfl = py.get("jacobian_faddeev_leverrier_crosscheck", {})
require(
    jfl.get("exact_rational_points") == 25
    and jfl.get("all_16_reversibility_subnetworks_covered") is True
    and jfl.get("all_matched") is True,
    "Python Faddeev-LeVerrier Jacobian cross-check not certified",
)

mp = py.get("multiprime_jacobian_slice_completeness", {})
require(
    len(mp.get("primes", [])) == 3
    and mp.get("coordinate_systems") == ["raw", "cone_1a", "cone_1b", "cone_2", "cone_3"]
    and mp.get("expected_h5_slices") == 6348
    and mp.get("all_nonempty_and_complete") is True
    and mp.get("all_H4_K4_H5_matched_jacobian") is True,
    "Python multi-prime Jacobian slice-completeness cross-check not certified",
)

require(py["verifier"] != cf["verifier"], "Verifiers must identify distinctly")
require(py["theorem1_a6_factorization"] == cf["theorem1_a6_factorization"] == cfull["theorem1_a6_factorization"],
        "Theorem 1 payload mismatch across Python and C++17")
require(py["theorem1_a6_factorization"].get("matches_lean_a6Tilde") is True,
        "Theorem 1 receipt missing machine-linked Lean NetworkSpec.a6Tilde match")
for k in range(1, 7):
    key = f"a{k}"
    require(py["theorem2_a_coeffs"][key] == cf["theorem2_global_positivity"][key] == cfull["theorem2_global_positivity"][key],
            f"Coefficient {key} stats mismatch across Python and C++17")
require(cf["theorem2_global_positivity"] == cfull["theorem2_global_positivity"],
        "Theorem 2 global H2..K4 mismatch between fast and full C++17")

raw_h5_fast = cf.get("raw_h5_summary", {})
raw_h5_full = cfull.get("raw_h5_summary", {})
require(
    raw_h5_fast.get("raw_h5_slices") == 6348,
    f"C++17 fast raw_h5_summary slice count mismatch: {raw_h5_fast!r}",
)
require(
    raw_h5_full.get("checked") is True
    and raw_h5_full.get("raw_h5_slices") == 6348
    and raw_h5_full.get("raw_h5_monomials") == 322804090
    and raw_h5_full.get("raw_h5_neg_monomials") == 670974,
    f"C++17 full raw_h5_summary mismatch (expected 6348 slices, 322804090 monomials, 670974 neg): {raw_h5_full!r}",
)

expected_n4 = {"H2": 4, "H3": 7, "H4": 9, "K4": 10}
for m, exp_n4 in expected_n4.items():
    py_m = py["theorem2_n4_minors"][m]
    cf_m = cf["theorem2_global_positivity"][m]
    cfull_m = cfull["theorem2_global_positivity"][m]
    require(
        py_m["n4_slices"] == cf_m["n4_slices"] == cfull_m["n4_slices"] == exp_n4,
        f"N4 slice count mismatch for {m}: py={py_m['n4_slices']} fast={cf_m['n4_slices']} full={cfull_m['n4_slices']} expected={exp_n4}",
    )
    require(
        py_m["n4_terms"] == cf_m["n4_terms"] == cfull_m["n4_terms"] and py_m["n4_neg"] == 0,
        f"N4 term count or sign mismatch for {m}",
    )

require(len(py["theorem3_cones"]) == 4 and len(cf["theorem3_cones"]) == 4 and len(cfull["theorem3_cones"]) == 4,
        "Expected 4 cones")
shared_keys = [
    "name", "a5_slices", "a5_max_step", "a5_n4_strict_pos",
    "a6_tilde_terms", "a6_tilde_neg", "D_terms", "D_boundary_strict_pos",
    "total_h5_slices", "n4_h5_slices", "n4_h5_boundary_strict_pos",
    "amgm_squares", "amgm_fail_slices", "amgm_touched_slices", "amgm_n4_touched",
    "amgm_sha256", "n4_slices_sha256", "spot_slices_sha256", "touched_slices_sha256",
]
for i in range(4):
    cp, c1, c2 = py["theorem3_cones"][i], cf["theorem3_cones"][i], cfull["theorem3_cones"][i]
    for k in shared_keys:
        require(cp[k] == c1[k] == c2[k], f"Cone {cp['name']} mismatch on key {k}: py={cp[k]!r} fast={c1[k]!r} full={c2[k]!r}")
    require(c2["checked_h5_slices"] == c2["total_h5_slices"] == 6348,
            f"Cone {c2['name']} full mode did not check all 6,348 slices")
print("LAYER2C_CROSS_VERIFIER_SHA256_MATCH_ALL_4_CONES: PASS")
PYEOF
}

if [ "${1:-}" = "--check-manifest-only" ]; then
  shift
  TARGET_DIR="${1:-$ROOT}"
  verify_manifest_and_inventory "$TARGET_DIR"
  exit 0
fi

if [ "${1:-}" = "--check-receipts-only" ]; then
  shift
  if [ "$#" -ne 3 ]; then
    echo "Usage: verify_all.sh --check-receipts-only <py_json> <cpp_fast_json> <cpp_full_json>" >&2
    exit 1
  fi
  verify_receipts_cross_check "$1" "$2" "$3"
  exit 0
fi

TECTONIC="$(resolve_tectonic)"
CXX="$(resolve_cxx)"
VERIFY_THREADS="${VERIFY_THREADS:-6}"
ANCHORED_FLAG="no"
if [ -n "${EXPECTED_MANIFEST_SHA256+x}" ]; then
  ANCHORED_FLAG="yes"
fi

TMP_BASE="$(cd "${TMPDIR:-/tmp}" && pwd -P)"
TMP_WORK="$(mktemp -d "$TMP_BASE/mapk_hopf_verify_all.XXXXXX")"
TMP_WORK="$(cd "$TMP_WORK" && pwd -P)"
trap 'rm -rf "$TMP_WORK"' EXIT

echo "=== [0/5] Pre-run MANIFEST.sha256 inventory, permission, size, & O_NONBLOCK|O_NOFOLLOW hash check ==="
verify_manifest_and_inventory "$ROOT"
INIT_MANIFEST_SHA256="$(sha256_regular_file "$ROOT/MANIFEST.sha256")"

echo "=== [1/5] Layer 1: Pure Zero-Mathlib Lean 4.36.0 (3 independent proof kernels across 4 runs) ==="
PYTHON_BIN="$PY" "$ROOT/lean/verify_lean.sh"

echo "=== [2/5] Layer 2: Zero-float exact verifiers (Python stdlib cross-checker + C++17 -O3 / ASan+UBSan / full 4-cone sweep) ==="
"$PY" -O -B "$ROOT/verifiers/verify_mapk_python.py" \
  > "$TMP_WORK/py_out.json" 2> "$TMP_WORK/py.err"
if [ -s "$TMP_WORK/py.err" ]; then
  echo "ERROR: Python exact verifier wrote unexpected stderr:" >&2
  cat "$TMP_WORK/py.err" >&2
  exit 1
fi
cmp -s "$TMP_WORK/py_out.json" "$ROOT/receipts/verifiers/python_exact_summary.json" \
  || { echo "ERROR: Fresh Python exact output does not match archived receipt!" >&2; exit 1; }
echo "LAYER2A_PYTHON_EXACT_EQ_RECEIPT_EMPTY_STDERR: PASS"

"$CXX" -std=c++17 -O3 -Wall -Wextra -Werror -pthread \
  "$ROOT/verifiers/verify_mapk_cpp.cpp" -o "$TMP_WORK/verify_mapk_o3"
"$CXX" -std=c++17 -O1 -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -Wall -Wextra -Werror -pthread \
  "$ROOT/verifiers/verify_mapk_cpp.cpp" -o "$TMP_WORK/verify_mapk_san"

"$TMP_WORK/verify_mapk_o3" --mode fast --threads "$VERIFY_THREADS" \
  > "$TMP_WORK/cpp_o3_fast.json" 2> "$TMP_WORK/cpp_o3_fast.err"
if [ -s "$TMP_WORK/cpp_o3_fast.err" ]; then
  echo "ERROR: C++17 -O3 fast verifier wrote unexpected stderr:" >&2
  cat "$TMP_WORK/cpp_o3_fast.err" >&2
  exit 1
fi
"$TMP_WORK/verify_mapk_san" --mode fast --threads "$VERIFY_THREADS" \
  > "$TMP_WORK/cpp_san_fast.json" 2> "$TMP_WORK/cpp_san_fast.err"
if [ -s "$TMP_WORK/cpp_san_fast.err" ]; then
  echo "ERROR: C++17 ASan/UBSan fast verifier wrote unexpected stderr:" >&2
  cat "$TMP_WORK/cpp_san_fast.err" >&2
  exit 1
fi
cmp -s "$TMP_WORK/cpp_o3_fast.json" "$TMP_WORK/cpp_san_fast.json" \
  || { echo "ERROR: C++17 -O3 and ASan/UBSan fast outputs differ!" >&2; exit 1; }
cmp -s "$TMP_WORK/cpp_o3_fast.json" "$ROOT/receipts/verifiers/cpp17_fast_summary.json" \
  || { echo "ERROR: Fresh C++17 fast output does not match archived receipt!" >&2; exit 1; }

"$TMP_WORK/verify_mapk_o3" --mode full --threads "$VERIFY_THREADS" \
  > "$TMP_WORK/cpp_o3_full.json" 2> "$TMP_WORK/cpp_o3_full.err"
if [ -s "$TMP_WORK/cpp_o3_full.err" ]; then
  echo "ERROR: C++17 -O3 full verifier wrote unexpected stderr:" >&2
  cat "$TMP_WORK/cpp_o3_full.err" >&2
  exit 1
fi
cmp -s "$TMP_WORK/cpp_o3_full.json" "$ROOT/receipts/verifiers/cpp17_full_summary.json" \
  || { echo "ERROR: Fresh C++17 full 4-cone sweep output does not match archived receipt!" >&2; exit 1; }

verify_receipts_cross_check "$TMP_WORK/py_out.json" "$TMP_WORK/cpp_o3_fast.json" "$TMP_WORK/cpp_o3_full.json"
echo "LAYER2B_CPP17_O3_EQ_ASAN_UBSAN_AND_FULL_25392_SLICES_EMPTY_STDERR: PASS"

echo "=== [3/5] Layer 3: Adversarial tamper, manifest security, & deep text/PDF hygiene suite ==="
OMP_NUM_THREADS="${OMP_NUM_THREADS:-2}" "$PY" -O -B "$ROOT/audit/tamper_suite.py" \
  --bundle-root "$ROOT" \
  --out-json "$TMP_WORK/tamper_summary.json"

echo "=== [4/5] Layer 4: 2/2 bit-exact deterministic Tectonic PDF & 0-warning check ==="
mkdir -p "$TMP_WORK/pdf1" "$TMP_WORK/pdf2"
cp "$ROOT/paper/mapk_4intm_hopf_cert.tex" "$TMP_WORK/pdf1/"
cp "$ROOT/paper/mapk_4intm_hopf_cert.tex" "$TMP_WORK/pdf2/"

(cd "$TMP_WORK/pdf1" && TZ=UTC SOURCE_DATE_EPOCH=1798329600 "$TECTONIC" -X compile --reruns 2 --keep-logs mapk_4intm_hopf_cert.tex) \
  > "$TMP_WORK/tectonic_run1_stdout.log" 2>&1
(cd "$TMP_WORK/pdf2" && TZ=UTC SOURCE_DATE_EPOCH=1798329600 "$TECTONIC" -X compile --reruns 2 --keep-logs mapk_4intm_hopf_cert.tex) \
  > "$TMP_WORK/tectonic_run2_stdout.log" 2>&1

cmp -s "$TMP_WORK/pdf1/mapk_4intm_hopf_cert.pdf" "$TMP_WORK/pdf2/mapk_4intm_hopf_cert.pdf" \
  || { echo "ERROR: Tectonic PDF builds 1 and 2 are NOT bit-exact!" >&2; exit 1; }
cmp -s "$TMP_WORK/pdf1/mapk_4intm_hopf_cert.pdf" "$ROOT/paper/mapk_4intm_hopf_cert.pdf" \
  || { echo "ERROR: Fresh Tectonic PDF does NOT match archived paper/mapk_4intm_hopf_cert.pdf!" >&2; exit 1; }

for logf in \
  "$TMP_WORK/tectonic_run1_stdout.log" \
  "$TMP_WORK/tectonic_run2_stdout.log" \
  "$TMP_WORK/pdf1/mapk_4intm_hopf_cert.log" \
  "$TMP_WORK/pdf2/mapk_4intm_hopf_cert.log"; do
  set +e
  grep -iE 'warning:|overfull|underfull|undefined reference|multiply-defined|rerun to get' "$logf"
  grc=$?
  set -e
  if [ "$grc" -eq 0 ]; then
    echo "ERROR: LaTeX/Tectonic warning or box issue detected in $logf" >&2
    exit 1
  elif [ "$grc" -ne 1 ]; then
    echo "ERROR: grep failed (rc=$grc) while inspecting $logf" >&2
    exit 1
  fi
done
PDF_SHA="$(sha256_regular_file "$ROOT/paper/mapk_4intm_hopf_cert.pdf")"
echo "PDF_REPRODUCIBILITY_2OF2_BIT_EXACT_ZERO_WARNINGS: PASS (sha256=$PDF_SHA)"

echo "=== [5/5] Post-run MANIFEST.sha256 hash, continuity, & exact inventory verification ==="
verify_manifest_and_inventory "$ROOT"
FINAL_MANIFEST_SHA256="$(sha256_regular_file "$ROOT/MANIFEST.sha256")"
if [ "$INIT_MANIFEST_SHA256" != "$FINAL_MANIFEST_SHA256" ]; then
  echo "ERROR: MANIFEST.sha256 changed during read-only run ($INIT_MANIFEST_SHA256 != $FINAL_MANIFEST_SHA256)" >&2
  exit 1
fi
echo "MANIFEST_DIGEST_CONTINUITY_OK: $FINAL_MANIFEST_SHA256 (anchored=$ANCHORED_FLAG)"
echo "=== ALL VERIFICATION GATES PASSED (100% READ-ONLY CLEAN-ROOM REPLAY, anchored=$ANCHORED_FLAG) ==="
