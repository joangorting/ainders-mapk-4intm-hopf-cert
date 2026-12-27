#!/usr/bin/env bash
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
#
# Read-only clean-room Layer 1 Lean 4.36.0 verifier across 3 independent proof kernels in 4 runs:
#   Run 1: lake --wfail build MapkHopfCert
#   Gate 2: Strict #print axioms check (exact 38-theorem coverage, <= {propext, Classical.choice, Quot.sound})
#   Run 2: leanchecker --fresh -v MapkHopfCert
#   Run 3: nanoda_bin (independent Rust kernel)
#   Run 4: con-ron --verified --jobs=2 (independent verified Rust kernel)
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
BUNDLE_ROOT="$(cd "$SCRIPT_DIR/.." && pwd -P)"
PYTHON_BIN="${PYTHON_BIN:-python3}"

# Parse and verify exact NDJSON declaration-count decomposition:
#   nanoda == unique_decls, con-ron == top_level, nanoda - con-ron == ctors + recs + quots
# Explicit RuntimeError checks (never stripped by python3 -O).
check_kernel_counts() {
  local nd_log="$1"
  local na_log="$2"
  local cr_log="$3"
  "$PYTHON_BIN" -O -B - "$nd_log" "$na_log" "$cr_log" << 'PYEOF'
import re, sys

def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)

nd = open(sys.argv[1], encoding="utf-8").read()
na = open(sys.argv[2], encoding="utf-8").read()
cr = open(sys.argv[3], encoding="utf-8").read()
m_nd = re.search(r"unique_decls=(\d+), top_level=(\d+), ctors=(\d+), recs=(\d+), quots=(\d+)", nd)
m_na = re.search(r"Checked\s+(\d+)\s+declarations", na)
m_cr = re.search(r"accepted\s+(\d+)\s+declarations", cr)
require(bool(m_nd and m_na and m_cr), f"KERNEL_COUNT_PARSE_ERROR: nd={nd!r}, na={na!r}, cr={cr!r}")
u_decls, top_lvl, ctors, recs, quots = map(int, m_nd.groups())
n_na = int(m_na.group(1))
n_cr = int(m_cr.group(1))
require(n_na == u_decls, f"KERNEL_COUNT_MISMATCH: nanoda ({n_na}) != unique_decls ({u_decls})")
require(n_cr == top_lvl, f"KERNEL_COUNT_MISMATCH: con-ron ({n_cr}) != top_level ({top_lvl})")
require(
    n_na - n_cr == ctors + recs + quots,
    f"KERNEL_COUNT_DECOMPOSITION_MISMATCH: {n_na} - {n_cr} != {ctors}+{recs}+{quots}",
)
print(f"KERNEL_COUNT_DECOMPOSITION_OK: nanoda={n_na}, con-ron={n_cr}, diff={n_na-n_cr} == ctors({ctors}) + recs({recs}) + quots({quots})")
PYEOF
}

if [ "${1:-}" = "--check-kernel-counts" ]; then
  if [ "$#" -ne 4 ]; then
    echo "Usage: verify_lean.sh --check-kernel-counts <ndjson_log> <nanoda_log> <con_ron_log>" >&2
    exit 1
  fi
  check_kernel_counts "$2" "$3" "$4"
  exit 0
fi

resolve_toolchain() {
  if [ -n "${LEAN_TOOLCHAIN_BIN:-}" ] && [ -x "$LEAN_TOOLCHAIN_BIN/lean" ]; then
    echo "$LEAN_TOOLCHAIN_BIN"
    return 0
  fi
  local tc="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin"
  if [ -x "$tc/lean" ]; then
    echo "$tc"
    return 0
  fi
  echo "ERROR: Could not locate Lean 4.36.0 toolchain bin directory." >&2
  exit 1
}

TOOLCHAIN="$(resolve_toolchain)"
for bin in lean lake leanchecker leanexport nanoda_bin con-ron; do
  if [ ! -x "$TOOLCHAIN/$bin" ]; then
    echo "ERROR: Missing required toolchain binary: $TOOLCHAIN/$bin" >&2
    exit 1
  fi
done

TMP_BASE="$(cd "${TMPDIR:-/tmp}" && pwd -P)"
TMP_WORK="$(mktemp -d "$TMP_BASE/mapk_hopf_lean_verify.XXXXXX")"
TMP_WORK="$(cd "$TMP_WORK" && pwd -P)"
trap 'rm -rf "$TMP_WORK"' EXIT

OUT="$TMP_WORK/out"
mkdir -p "$OUT"

# Snapshot Lean source tree immutability before build
(cd "$SCRIPT_DIR" && find . -maxdepth 4 -not -path './.lake/*' -not -path './.lake' -type f | LC_ALL=C sort | xargs shasum -a 256) > "$TMP_WORK/src_before.sha256"

# Copy clean source files into isolated temporary workspace
WORK="$TMP_WORK/lean_proj"
mkdir -p "$WORK/MapkHopfCert"
cp "$SCRIPT_DIR/lean-toolchain" "$WORK/"
cp "$SCRIPT_DIR/lakefile.toml" "$WORK/"
cp "$SCRIPT_DIR/lake-manifest.json" "$WORK/"
cp "$SCRIPT_DIR/MapkHopfCert.lean" "$WORK/"
cp "$SCRIPT_DIR/CheckAxioms.lean" "$WORK/"
cp "$SCRIPT_DIR"/MapkHopfCert/*.lean "$WORK/MapkHopfCert/"

: > "$OUT/summary.log"

echo "=== [1/5] Run 1 — Official Lean 4.36.0 kernel (lake --wfail build) ==="
EXPECTED_LEAN_VER="$(sed -E 's/^.*:v?([0-9.]+).*$/\1/' "$SCRIPT_DIR/lean-toolchain" | tr -d '[:space:]')"
"$TOOLCHAIN/lean" --version | tee "$OUT/toolchain.log"
echo "  checker binary digests (runtime SHA-256):" | tee -a "$OUT/toolchain.log"
for bin in lean lake leanchecker leanexport nanoda_bin con-ron; do
  bin_sha="$("$PYTHON_BIN" -O -B -c 'import hashlib,sys; print(hashlib.sha256(open(sys.argv[1],"rb").read()).hexdigest())' "$TOOLCHAIN/$bin")"
  printf "    %-12s sha256=%s\n" "$bin" "$bin_sha" | tee -a "$OUT/toolchain.log"
done
ACTUAL_LEAN_VER="$(sed -nE 's/^Lean \(version ([^,]+),.*$/\1/p' "$OUT/toolchain.log" | head -n 1)"
if [ "$ACTUAL_LEAN_VER" != "$EXPECTED_LEAN_VER" ]; then
  echo "ERROR: Lean toolchain mismatch! Expected literal version '${EXPECTED_LEAN_VER}', got '${ACTUAL_LEAN_VER}'" >&2
  exit 1
fi
(cd "$WORK" && "$TOOLCHAIN/lake" --wfail build MapkHopfCert) 2>&1 | tee "$OUT/lake_build.log"
echo "GATE_1_LAKE_WFAIL_BUILD: PASS" | tee -a "$OUT/summary.log"

echo "=== [2/5] Strict axiom allowlist & duplicate-rejecting CheckAxioms gate ==="
(cd "$WORK" && "$TOOLCHAIN/lake" env "$TOOLCHAIN/lean" CheckAxioms.lean) 2>&1 | tee "$OUT/axioms.log"
"$PYTHON_BIN" -O -B "$BUNDLE_ROOT/verifiers/check_axioms_output.py" "$OUT/axioms.log"
echo "GATE_2_AXIOMS_STRICT: PASS" | tee -a "$OUT/summary.log"

echo "=== [3/5] Run 2 — Fresh official Lean 4.36.0 kernel replay (leanchecker --fresh) ==="
(cd "$WORK" && "$TOOLCHAIN/lake" env "$TOOLCHAIN/leanchecker" --fresh -v MapkHopfCert) 2>&1 | tee "$OUT/leanchecker_fresh.log"
echo "GATE_3_LEANCHECKER_FRESH: PASS" | tee -a "$OUT/summary.log"

TARGETS=(
  MapkHopfCert.ratq_ordered_field_witness
  MapkHopfCert.sigmaH_involutive
  MapkHopfCert.sigmaH_preserves_pos
  MapkHopfCert.four_cones_cover_pos_orthant
  MapkHopfCert.cone_symmetry_reduction
  MapkHopfCert.cone1a_param_sound
  MapkHopfCert.cone1b_param_sound
  MapkHopfCert.cone2_param_sound
  MapkHopfCert.cone3_param_sound
  MapkHopfCert.pure_imag_factor_H2
  MapkHopfCert.pure_imag_factor_H3
  MapkHopfCert.pure_imag_factor_M4
  MapkHopfCert.pure_imag_factor_H4
  MapkHopfCert.pure_imag_factor_K4
  MapkHopfCert.pure_imag_factor_H5_zero
  MapkHopfCert.no_pure_imag_root_of_hurwitz
  MapkHopfCert.no_zero_hopf_of_hurwitz
  MapkHopfCert.amgm_square_nonneg
  MapkHopfCert.amgm_slice_shift_sound
  MapkHopfCert.psatz_nonneg_of_identity
  MapkHopfCert.psatz_pos_of_strict_remainder
  MapkHopfCert.sum_slices_strict_pos
  MapkHopfCert.amgm_psatz_total_strict_pos
  MapkHopfCert.network_stoich_kernel_NE_zero
  MapkHopfCert.network_conservation_WN_zero
  MapkHopfCert.network_E_nonneg
  MapkHopfCert.permSp_invol
  MapkHopfCert.permRx_invol
  MapkHopfCert.permRay_invol
  MapkHopfCert.network_involution_N_equiv
  MapkHopfCert.network_involution_B_equiv
  MapkHopfCert.network_involution_E_equiv
  MapkHopfCert.reactionFlux_involution_equiv
  MapkHopfCert.jacobian_involution_conjugacy
  MapkHopfCert.a6_flux_factor_pos
  MapkHopfCert.a6_flux_factor_involution
  MapkHopfCert.a6_tilde_cone1a_pos
  MapkHopfCert.theorem4_global_no_pure_imag_eigenvalues
)

echo "=== Exporting declarations via leanexport & checking structural Name-tuple coverage ==="
(cd "$WORK" && "$TOOLCHAIN/lake" env "$TOOLCHAIN/leanexport" MapkHopfCert -- "${TARGETS[@]}") > "$TMP_WORK/mapk_hopf_cert.ndjson"
"$PYTHON_BIN" -O -B "$BUNDLE_ROOT/verifiers/check_ndjson_export.py" "$TMP_WORK/mapk_hopf_cert.ndjson" "${TARGETS[@]}" | tee "$OUT/ndjson_check.log"

echo "=== [4/5] Run 3 — Independent Rust kernel (nanoda_bin) ==="
cat > "$TMP_WORK/nanoda.json" <<JSONEOF
{
  "export_file_path": "$TMP_WORK/mapk_hopf_cert.ndjson",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true,
  "pp_to_stdout": true,
  "print_axioms": true
}
JSONEOF
"$TOOLCHAIN/nanoda_bin" "$TMP_WORK/nanoda.json" 2>&1 | tee "$OUT/nanoda.log"
grep -q "with no errors" "$OUT/nanoda.log" || { echo "ERROR: nanoda_bin did not report zero errors" >&2; exit 1; }
echo "GATE_4_NANODA_RUST_KERNEL: PASS" | tee -a "$OUT/summary.log"

echo "=== [5/5] Run 4 — Independent verified Rust kernel (con-ron --verified) ==="
"$TOOLCHAIN/con-ron" --verified --jobs=2 "$TMP_WORK/mapk_hopf_cert.ndjson" 2>&1 | tee "$OUT/con_ron.log"
grep -q "accepted .* declarations (--verified)" "$OUT/con_ron.log" || { echo "ERROR: con-ron --verified did not accept declarations" >&2; exit 1; }
echo "GATE_5_CON_RON_VERIFIED_KERNEL: PASS" | tee -a "$OUT/summary.log"

# Verify exact NDJSON declaration-count decomposition: nanoda - con-ron == ctors + recs + quots
check_kernel_counts "$OUT/ndjson_check.log" "$OUT/nanoda.log" "$OUT/con_ron.log"

rm -f "$TMP_WORK/mapk_hopf_cert.ndjson"

# Verify read-only immutability of source Lean tree
(cd "$SCRIPT_DIR" && find . -maxdepth 4 -not -path './.lake/*' -not -path './.lake' -type f | LC_ALL=C sort | xargs shasum -a 256) > "$TMP_WORK/src_after.sha256"
cmp -s "$TMP_WORK/src_before.sha256" "$TMP_WORK/src_after.sha256" || { echo "ERROR: Lean source tree was mutated during verification!" >&2; exit 1; }
echo "POST_CHECK_LEAN_TREE_IMMUTABLE: PASS" | tee -a "$OUT/summary.log"
echo "=== ALL 3 INDEPENDENT LEAN KERNELS ACROSS 4 RUNS PASSED ==="
