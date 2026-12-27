#!/usr/bin/env python3
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
"""Adversarial tamper, manifest security, and deep text/PDF hygiene suite.

Zero bare asserts (100% safe under `python3 -O`):
  - Positive hygiene regex self-test + full bundle text, raw PDF, decompressed Flate
    stream, and /ToUnicode page-text leak scan (catches all forbidden internal markers).
  - Multi-digit indirect /Length PDF fixture controls (valid + wrong-length negative).
  - Pure zero-Mathlib Lean 4.36.0 source hygiene scan.
  - Strict #print axioms parser controls (1 positive + 9 negative).
  - Kernel declaration-count decomposition controls (1 positive + 3 negative).
  - NDJSON structural export parser controls (1 positive + 6 negative).
  - Dual-verifier (pure Python stdlib + ASan/UBSan C++17) adversarial mutation controls:
    mutated stoichiometry N, mutated reactant B, negative E, broken kernel N*E,
    broken involution symmetry, sign-flipped a6, violated AM-GM discriminant (4ab < c^2),
    double-counted AM-GM donor conservation, malformed/unknown tamper directives,
    and tampered archived JSON receipt rejection.
  - Manifest security controls (17 controls: valid, missing/extra/corrupted file, CRLF,
    unsorted, symlink, FIFO, empty dir, world-writable mode, nested manifest,
    exact 9,999,999 vs 10,000,000 byte limit, valid/blank/malformed/wrong anchor;
    category totals are derived and verified at runtime from the registered controls).
"""
import argparse
import hashlib
import json
import os
import pathlib
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import zlib

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
DEFAULT_BUNDLE_ROOT = SCRIPT_DIR.parent
sys.path.insert(0, str(DEFAULT_BUNDLE_ROOT / "verifiers"))
from check_axioms_output import EXPECTED_THEOREMS  # noqa: E402


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def require_rejected_with(res: subprocess.CompletedProcess, pattern: str, label: str) -> None:
    require(res.returncode != 0, f"{label}: expected non-zero exit code, got 0")
    combined = (res.stdout or "") + "\n" + (res.stderr or "")
    require(
        re.search(pattern, combined, re.IGNORECASE) is not None,
        f"{label}: expected diagnostic matching {pattern!r}, got: {combined[-600:]!r}",
    )


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def clean_env_without_anchor(extra=None):
    env = dict(os.environ)
    env.pop("EXPECTED_MANIFEST_SHA256", None)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    if extra:
        env.update(extra)
    return env


def run_cmd(cmd, cwd=None, env=None, timeout=180):
    return subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        env=env if env is not None else clean_env_without_anchor(),
        capture_output=True,
        text=True,
        timeout=timeout,
    )


def resolve_cxx() -> str:
    cand = os.environ.get("CXX_BIN")
    if cand and os.access(cand, os.X_OK):
        return cand
    for name in ("clang++", "g++"):
        found = shutil.which(name)
        if found:
            return found
    raise RuntimeError("Could not locate C++17 compiler")


def _decode_utf16be_hex(hex_bytes: bytes) -> str:
    return bytes.fromhex(hex_bytes.decode("ascii")).decode("utf-16-be", errors="replace")


def _parse_tounicode_cmap(cmap_bytes: bytes):
    mapping = {}
    code_len = 2
    csr = re.search(rb"begincodespacerange(.*?)endcodespacerange", cmap_bytes, re.DOTALL)
    if csr:
        m = re.search(rb"<([0-9A-Fa-f]+)>\s*<([0-9A-Fa-f]+)>", csr.group(1))
        if m:
            code_len = max(1, len(m.group(1)) // 2)
    for sec in re.finditer(rb"beginbfchar(.*?)endbfchar", cmap_bytes, re.DOTALL):
        for m in re.finditer(rb"<([0-9A-Fa-f]+)>\s*<([0-9A-Fa-f]+)>", sec.group(1)):
            mapping[int(m.group(1), 16)] = _decode_utf16be_hex(m.group(2))
    for sec in re.finditer(rb"beginbfrange(.*?)endbfrange", cmap_bytes, re.DOTALL):
        body = sec.group(1)
        for m in re.finditer(
            rb"<([0-9A-Fa-f]+)>\s*<([0-9A-Fa-f]+)>\s*(?:<([0-9A-Fa-f]+)>|\[([^\]]+)\])",
            body,
            re.DOTALL,
        ):
            lo, hi = int(m.group(1), 16), int(m.group(2), 16)
            if m.group(3):
                base_val = int(m.group(3), 16)
                out_len = len(m.group(3))
                for offset in range(hi - lo + 1):
                    mapping[lo + offset] = _decode_utf16be_hex(
                        f"{base_val + offset:0{out_len}x}".encode("ascii")
                    )
            elif m.group(4):
                vals = re.findall(rb"<([0-9A-Fa-f]+)>", m.group(4))
                for offset, hv in enumerate(vals):
                    mapping[lo + offset] = _decode_utf16be_hex(hv)
    return code_len, mapping


def _unescape_pdf_literal(raw: bytes) -> bytes:
    out = bytearray()
    i, n = 0, len(raw)
    tr = {
        ord("n"): 10, ord("r"): 13, ord("t"): 9, ord("b"): 8,
        ord("f"): 12, ord("("): 40, ord(")"): 41, ord("\\"): 92,
    }
    while i < n:
        c = raw[i]
        if c == 92 and i + 1 < n:
            nxt = raw[i + 1]
            if nxt in tr:
                out.append(tr[nxt])
                i += 2
            elif nxt in b"\r\n":
                i += 2
                if nxt == 13 and i < n and raw[i] == 10:
                    i += 1
            elif 48 <= nxt <= 55:
                oct_d = bytes([nxt])
                j = i + 2
                while j < n and len(oct_d) < 3 and 48 <= raw[j] <= 55:
                    oct_d += bytes([raw[j]])
                    j += 1
                out.append(int(oct_d, 8) & 0xFF)
                i = j
            else:
                out.append(nxt)
                i += 2
        else:
            out.append(c)
            i += 1
    return bytes(out)


def extract_pdf_searchable_and_page_text(pdf_bytes: bytes):
    objs = {}
    deferred_refs = []
    compressed_spans = []
    pos = 0
    n = len(pdf_bytes)
    obj_re = re.compile(rb"(\d+)\s+(\d+)\s+obj\b")
    while pos < n:
        m = obj_re.search(pdf_bytes, pos)
        if not m:
            break
        obj_num = int(m.group(1))
        cur = m.end()
        endobj_pos = pdf_bytes.find(b"endobj", cur)
        require(endobj_pos != -1, f"Missing endobj for PDF object {obj_num}")
        stream_m = re.search(rb"\bstream(?:\r\n|\n|\r)", pdf_bytes[cur:endobj_pos])
        if stream_m:
            header = pdf_bytes[cur : cur + stream_m.start()]
            sdata_start = cur + stream_m.end()
            lm_ref = re.search(rb"/Length\s+(\d+)\s+\d+\s+R\b", header)
            if lm_ref:
                endstream_pos = pdf_bytes.find(b"endstream", sdata_start)
                require(endstream_pos != -1, f"Missing endstream for indirect /Length object {obj_num}")
                after_endstream = pdf_bytes.find(b"endobj", endstream_pos)
                require(after_endstream != -1, f"Missing endobj for indirect /Length object {obj_num}")
                deferred_refs.append((obj_num, int(lm_ref.group(1)), header, sdata_start))
                pos = after_endstream + 6
                continue
            lm = re.search(rb"/Length\s+(\d+)(?!\d|\s+\d+\s+R\b)", header)
            require(lm is not None, f"PDF stream object {obj_num} lacks /Length")
            length = int(lm.group(1))
            sdata = pdf_bytes[sdata_start : sdata_start + length]
            require(len(sdata) == length, f"Truncated PDF stream in object {obj_num}")
            tail_check = pdf_bytes[sdata_start + length : sdata_start + length + 32]
            require(
                re.match(rb"\s*endstream\b", tail_check) is not None,
                f"Missing endstream after /Length bytes in PDF object {obj_num}",
            )
            after_endstream = pdf_bytes.find(b"endobj", sdata_start + length)
            require(after_endstream != -1, f"Missing endobj after stream in object {obj_num}")
            if b"/FlateDecode" in header:
                compressed_spans.append((sdata_start, sdata_start + length))
            objs[obj_num] = (header, sdata)
            pos = after_endstream + 6
            continue
        else:
            objs[obj_num] = (pdf_bytes[cur:endobj_pos], None)
            pos = endobj_pos + 6

    for obj_num, len_ref, header, sdata_start in deferred_refs:
        require(len_ref in objs, f"Missing indirect /Length object {len_ref} for stream {obj_num}")
        length = int(objs[len_ref][0].strip())
        sdata = pdf_bytes[sdata_start : sdata_start + length]
        require(len(sdata) == length, f"Truncated PDF stream in object {obj_num}")
        tail_check = pdf_bytes[sdata_start + length : sdata_start + length + 32]
        require(
            re.match(rb"\s*endstream\b", tail_check) is not None,
            f"Missing endstream after indirect /Length bytes in PDF object {obj_num}",
        )
        if b"/FlateDecode" in header:
            compressed_spans.append((sdata_start, sdata_start + length))
        objs[obj_num] = (header, sdata)

    compressed_spans.sort()
    raw_outer_parts = []
    cursor = 0
    for s_lo, s_hi in compressed_spans:
        if cursor < s_lo:
            raw_outer_parts.append(pdf_bytes[cursor:s_lo])
        raw_outer_parts.append(b"\n")
        cursor = max(cursor, s_hi)
    if cursor < n:
        raw_outer_parts.append(pdf_bytes[cursor:])
    raw_outer_bytes = b"".join(raw_outer_parts)

    decompressed = {}
    flate_count = 0
    for num, (hdr, data) in list(objs.items()):
        if data is not None:
            if b"/FlateDecode" in hdr:
                dobj = zlib.decompressobj()
                dec = dobj.decompress(data) + dobj.flush()
                require(dobj.eof and len(dobj.unused_data) == 0,
                        f"Incomplete or trailing bytes in FlateDecode stream {num}")
                flate_count += 1
            else:
                dec = data
            decompressed[num] = dec
            if re.search(rb"/Type\s*/ObjStm\b", hdr):
                n_m = re.search(rb"/N\s+(\d+)", hdr)
                f_m = re.search(rb"/First\s+(\d+)", hdr)
                require(n_m is not None and f_m is not None, f"ObjStm {num} missing /N or /First")
                n_objs = int(n_m.group(1))
                first_off = int(f_m.group(1))
                idx_nums = [int(x) for x in dec[:first_off].split()]
                require(len(idx_nums) >= 2 * n_objs, f"ObjStm {num} truncated index")
                pairs = [(idx_nums[2 * i], idx_nums[2 * i + 1]) for i in range(n_objs)]
                body = dec[first_off:]
                for i, (sub_num, rel_off) in enumerate(pairs):
                    end_off = pairs[i + 1][1] if i + 1 < n_objs else len(body)
                    objs[sub_num] = (body[rel_off:end_off], None)

    font_cmaps = {}
    for num, (hdr, _) in objs.items():
        tu = re.search(rb"/ToUnicode\s+(\d+)\s+\d+\s+R", hdr)
        if tu and int(tu.group(1)) in decompressed:
            font_cmaps[num] = _parse_tounicode_cmap(decompressed[int(tu.group(1))])

    def decode_cid_bytes(b: bytes, fspec):
        if fspec is None:
            return b.decode("latin1", errors="ignore")
        clen, cmap = fspec
        return "".join(
            cmap.get(int.from_bytes(b[k : k + clen], "big"), "")
            for k in range(0, len(b) - clen + 1, clen)
        )

    page_texts = []
    for num, (hdr, _) in sorted(objs.items()):
        if re.search(rb"/Type\s*/Page\b(?!s)", hdr):
            res_hdr = hdr
            rm = re.search(rb"/Resources\s+(\d+)\s+\d+\s+R", hdr)
            if rm and int(rm.group(1)) in objs:
                res_hdr = objs[int(rm.group(1))][0]
            fdict_text = res_hdr
            fm_ref = re.search(rb"/Font\s+(\d+)\s+\d+\s+R", res_hdr)
            if fm_ref and int(fm_ref.group(1)) in objs:
                fdict_text = objs[int(fm_ref.group(1))][0]
            font_map = {}
            for fn, fobj in re.findall(rb"/([A-Za-z0-9_.-]+)\s+(\d+)\s+\d+\s+R", fdict_text):
                fnum = int(fobj)
                if fnum in font_cmaps:
                    font_map[fn.decode("ascii")] = font_cmaps[fnum]
            content_nums = []
            cm_arr = re.search(rb"/Contents\s*\[([^\]]+)\]", hdr)
            if cm_arr:
                content_nums = [int(x) for x in re.findall(rb"(\d+)\s+\d+\s+R", cm_arr.group(1))]
            else:
                cm_one = re.search(rb"/Contents\s+(\d+)\s+\d+\s+R", hdr)
                if cm_one:
                    content_nums = [int(cm_one.group(1))]
            stream = b"\n".join(decompressed[c] for c in content_nums if c in decompressed)

            tokens = []
            i, slen = 0, len(stream)
            while i < slen:
                ch = stream[i : i + 1]
                if ch in b" \t\r\n\f\x00":
                    i += 1
                elif ch == b"%":
                    nl = stream.find(b"\n", i)
                    i = slen if nl == -1 else nl + 1
                elif ch == b"(":
                    depth, j = 1, i + 1
                    while j < slen and depth > 0:
                        if stream[j] == 92:
                            j += 2
                            continue
                        if stream[j] == 40:
                            depth += 1
                        elif stream[j] == 41:
                            depth -= 1
                        j += 1
                    tokens.append(("STR", _unescape_pdf_literal(stream[i + 1 : j - 1])))
                    i = j
                elif ch == b"<" and stream[i : i + 2] != b"<<":
                    end = stream.find(b">", i + 1)
                    hex_b = re.sub(rb"\s+", b"", stream[i + 1 : end])
                    if len(hex_b) % 2 == 1:
                        hex_b += b"0"
                    tokens.append(("HEX", bytes.fromhex(hex_b.decode("ascii"))))
                    i = end + 1
                elif ch in b"[]":
                    tokens.append(("BRK", ch.decode("ascii")))
                    i += 1
                elif ch == b"/":
                    m_tok = re.match(rb"/([^\s()<>\[\]{}/%]+)", stream[i:])
                    tokens.append(("NAME", m_tok.group(1).decode("ascii", errors="ignore")))
                    i += m_tok.end()
                else:
                    m_tok = re.match(rb"[^\s()<>\[\]{}/%]+", stream[i:])
                    tokens.append(("OP", m_tok.group(0).decode("ascii", errors="ignore")))
                    i += m_tok.end()

            cur_font = None
            out_parts = []
            idx = 0
            while idx < len(tokens):
                kind, val = tokens[idx]
                if kind == "OP" and val == "Tf" and idx >= 2 and tokens[idx - 2][0] == "NAME":
                    cur_font = font_map.get(tokens[idx - 2][1])
                elif kind == "OP" and val in ("Tj", "'", '"') and idx >= 1 and tokens[idx - 1][0] in ("STR", "HEX"):
                    out_parts.append(decode_cid_bytes(tokens[idx - 1][1], cur_font))
                elif kind == "OP" and val == "TJ":
                    j = idx - 1
                    if j >= 0 and tokens[j] == ("BRK", "]"):
                        j -= 1
                        items = []
                        while j >= 0 and tokens[j] != ("BRK", "["):
                            items.append(tokens[j])
                            j -= 1
                        items.reverse()
                        for ik, iv in items:
                            if ik in ("STR", "HEX"):
                                out_parts.append(decode_cid_bytes(iv, cur_font))
                            elif ik == "OP":
                                try:
                                    if float(iv) < -120:
                                        out_parts.append(" ")
                                except ValueError:
                                    pass
                idx += 1
            page_texts.append("".join(out_parts))

    searchable_blobs = [raw_outer_bytes]
    for num, (hdr, _) in sorted(objs.items()):
        searchable_blobs.append(hdr)
        if num in decompressed:
            searchable_blobs.append(decompressed[num])
    all_raw_text = "\n".join(b.decode("latin1", errors="ignore") for b in searchable_blobs)
    all_page_text = "\n".join(page_texts)
    require(flate_count >= 5, f"Expected >= 5 FlateDecode streams in PDF, got {flate_count}")
    require(len(page_texts) >= 6, f"Expected >= 6 pages decoded from PDF, got {len(page_texts)}")
    return all_raw_text, all_page_text, flate_count, len(page_texts)



BANNED_TOKEN_SHA256 = {
    "b41561cf03183c9187b6f1351b452fc7cd335f48380664f405e2686cd02d6f3e": "private_host_1",
    "d2dae6d1b4625413eade8cafcb06d6d000fdb57d963fc3c5c497084d42288319": "private_user_1",
    "b4210ac5d2f7533329d7c9cc9de402c5bfe65375384582bc52e9ea0e487fe42c": "private_host_2",
    "075ab687aecc6793c4b6fdd693fb94a6086e0daad494a0f775445b948317cda3": "stale_proj_1",
    "b1259335083a0f7b26d107555cdd9d5fe688d1f94f409bf747fe3b5c47a61b7b": "stale_proj_2",
    "5f69bd24a43ba19099db9c59504a7ae95055282bad9312be48ccd1d926d36e7c": "internal_id_1",
}


def scan_banned_token_hashes(text: str, banned_hashes: dict):
    hits = []
    seen = set()
    for m in re.finditer(r"[A-Za-z0-9_]+", text):
        raw = m.group(0).lower()
        if raw not in seen:
            seen.add(raw)
            dig = hashlib.sha256(raw.encode("utf-8")).hexdigest()
            if dig in banned_hashes:
                hits.append((banned_hashes[dig], raw))
        if "_" in raw:
            for part in raw.split("_"):
                if part and part not in seen:
                    seen.add(part)
                    dig = hashlib.sha256(part.encode("utf-8")).hexdigest()
                    if dig in banned_hashes:
                        hits.append((banned_hashes[dig], part))
    return hits


def build_banned_patterns():
    frags = [
        ("rc_tag", r"\b" + "r" + "c" + r"[0-9]+\b"),
        ("rc_release_dir", "r" + "c" + r"[0-9]+_release"),
        ("trk_prefix", "tra" + "ck_"),
        ("draft_todo", r"\b" + "TO" + "DO" + r"\b"),
        ("draft_fixme", r"\b" + "FIX" + "ME" + r"\b"),
        ("draft_tbd", r"\b" + "TB" + "D" + r"\b"),
        ("draft_wip", r"\b" + "WI" + "P" + r"\b"),
        ("local_mac_home", "/Us" + "ers/"),
        ("local_linux_home", "/ho" + "me/"),
        ("file_uri", "fi" + "le://"),
        ("secret_sk", r"\bsk-" + r"[A-Za-z0-9]{16,}"),
        ("secret_ghp", "gh" + "p_" + r"[A-Za-z0-9]{16,}"),
        ("secret_aiza", "AI" + "za" + r"[A-Za-z0-9_-]{20,}"),
        ("secret_akia", "AK" + "IA" + r"[0-9A-Z]{16}"),
    ]
    return [
        (label, re.compile(pat, re.IGNORECASE if label in ("rc_tag", "rc_release_dir") else 0))
        for label, pat in frags
    ]


def make_valid_axioms_text() -> str:
    lines = []
    for t in EXPECTED_THEOREMS:
        lines.append(f"'{t}' depends on axioms: [propext, Classical.choice, Quot.sound]")
    return "\n".join(lines) + "\n"


def make_valid_ndjson_lines():
    lines = [
        {
            "meta": {
                "exporter": {"name": "lean4export", "version": "3.1.0"},
                "format": {"version": "3.1.0"},
                "lean": {"githash": "611c117", "version": "4.36.0"},
            }
        },
        {"in": 1, "str": {"pre": 0, "str": "MapkHopfCert"}},
        {"in": 2, "str": {"pre": 0, "str": "propext"}},
        {"in": 3, "str": {"pre": 0, "str": "Classical"}},
        {"in": 4, "str": {"pre": 3, "str": "choice"}},
        {"in": 5, "str": {"pre": 0, "str": "Quot"}},
        {"in": 6, "str": {"pre": 5, "str": "sound"}},
        {"in": 7, "str": {"pre": 0, "str": "p"}},
        {"ie": 0, "sort": 0},
        {"ie": 1, "bvar": 0},
        {"ie": 2, "forallE": {"name": 7, "type": 0, "body": 0, "binderInfo": "default"}},
        {"ie": 3, "lam": {"name": 7, "type": 0, "body": 1, "binderInfo": "default"}},
        {"axiom": {"name": 2, "levelParams": [], "type": 0, "isUnsafe": False}},
        {"axiom": {"name": 4, "levelParams": [], "type": 0, "isUnsafe": False}},
        {"axiom": {"name": 6, "levelParams": [], "type": 0, "isUnsafe": False}},
    ]
    next_nid = 10
    for t in EXPECTED_THEOREMS:
        suffix = t.split(".", 1)[1]
        lines.append({"in": next_nid, "str": {"pre": 1, "str": suffix}})
        lines.append({"thm": {"name": next_nid, "levelParams": [], "type": 2, "value": 3, "all": [next_nid]}})
        next_nid += 1
    return lines


def write_ndjson(path: pathlib.Path, records) -> None:
    with open(path, "wb") as f:
        for rec in records:
            f.write((json.dumps(rec, separators=(",", ":")) + "\n").encode("utf-8"))


def build_valid_manifest_dir(dest: pathlib.Path) -> pathlib.Path:
    if dest.exists():
        shutil.rmtree(dest)
    dest.mkdir(parents=True)
    (dest / "sub").mkdir()
    (dest / "alpha.txt").write_bytes(b"alpha-content\n")
    (dest / "sub" / "beta.txt").write_bytes(b"beta-content\n")
    entries = []
    for rel in sorted(["alpha.txt", "sub/beta.txt"]):
        dig = sha256_bytes((dest / rel).read_bytes())
        entries.append(f"{dig}  {rel}")
    (dest / "MANIFEST.sha256").write_bytes(("\n".join(entries) + "\n").encode("utf-8"))
    return dest


def main() -> None:
    parser = argparse.ArgumentParser(description="Adversarial tamper, manifest, and hygiene suite")
    parser.add_argument("--bundle-root", default=str(DEFAULT_BUNDLE_ROOT))
    parser.add_argument("--out-json", default="")
    args = parser.parse_args()

    root = pathlib.Path(args.bundle_root).resolve()
    py = sys.executable
    cxx = resolve_cxx()
    verify_all = root / "verify_all.sh"
    verify_lean = root / "lean" / "verify_lean.sh"
    check_axioms = root / "verifiers" / "check_axioms_output.py"
    check_ndjson = root / "verifiers" / "check_ndjson_export.py"
    py_verifier = root / "verifiers" / "verify_mapk_python.py"
    cpp_verifier_src = root / "verifiers" / "verify_mapk_cpp.cpp"
    pdf_path = root / "paper" / "mapk_4intm_hopf_cert.pdf"

    controls = []

    def record(name: str, kind: str, category: str = "general", detail: str = "ok") -> None:
        controls.append({"name": name, "kind": kind, "category": category, "detail": detail})

    with tempfile.TemporaryDirectory(prefix="mapk_tamper_") as td:
        tmp = pathlib.Path(td)

        # 1. Hygiene regex + SHA-256 token-hash positive self-test + full bundle text & PDF Flate-stream scan
        banned = build_banned_patterns()
        sample_triggers = {
            "rc_tag": "release " + "RC" + "1 note",
            "rc_release_dir": "dir/" + "r" + "c" + "2_release/file",
            "trk_prefix": "dir " + "tra" + "ck_foo",
            "draft_todo": "TO" + "DO fix",
            "draft_fixme": "FIX" + "ME now",
            "draft_tbd": "TB" + "D later",
            "draft_wip": "WI" + "P draft",
            "local_mac_home": "/Us" + "ers/alice/x",
            "local_linux_home": "/ho" + "me/alice/x",
            "file_uri": "fi" + "le:///tmp/x",
            "secret_sk": "sk-" + "AbCdEfGh1234567890",
            "secret_ghp": "gh" + "p_" + "AbCdEfGh1234567890",
            "secret_aiza": "AI" + "za" + "SyAbCdEfGh1234567890123",
            "secret_akia": "AK" + "IA" + "0123456789ABCDEF",
        }
        for label, pat in banned:
            require(
                pat.search(sample_triggers[label]) is not None,
                f"Hygiene regex self-test failed to trigger for {label}",
            )
        for dig in BANNED_TOKEN_SHA256:
            require(re.fullmatch(r"[0-9a-f]{64}", dig) is not None, f"Invalid SHA-256 digest in BANNED_TOKEN_SHA256: {dig!r}")
        canary_tok = "synthetic_canary_token_99"
        canary_map = {hashlib.sha256(canary_tok.encode("utf-8")).hexdigest(): "canary"}
        require(len(scan_banned_token_hashes(f"path/{canary_tok.upper()}.txt", canary_map)) == 1,
                "SHA-256 token-hash self-test failed on case-insensitive path token")
        require(len(scan_banned_token_hashes(f"prefix_{canary_tok}_suffix", {hashlib.sha256(b"canary").hexdigest(): "sub"})) == 1,
                "SHA-256 token-hash self-test failed on underscore subtoken")
        require(len(scan_banned_token_hashes("clean public release text", canary_map)) == 0,
                "SHA-256 token-hash self-test false positive on clean text")
        record("pos_hygiene_regex_and_hash_self_test", "positive", "hygiene_fixture",
               f"patterns={len(banned)},hashed_tokens={len(BANNED_TOKEN_SHA256)}")

        scanned_files = 0
        for p in sorted(root.rglob("*")):
            if not p.is_file():
                continue
            rel = p.relative_to(root).as_posix()
            for label, pat in banned:
                require(pat.search(rel) is None, f"Forbidden filename marker ({label}) in {rel}")
            rel_hits = scan_banned_token_hashes(rel, BANNED_TOKEN_SHA256)
            require(not rel_hits, f"Forbidden hashed filename token ({rel_hits}) in {rel}")
            if p.suffix.lower() == ".pdf":
                pdf_bytes = p.read_bytes()
                raw_txt, page_txt, n_flate, n_pages = extract_pdf_searchable_and_page_text(pdf_bytes)
                for label, pat in banned:
                    require(pat.search(raw_txt) is None, f"Forbidden marker ({label}) in PDF raw/Flate streams: {rel}")
                    require(pat.search(page_txt) is None, f"Forbidden marker ({label}) in PDF /ToUnicode page text: {rel}")
                raw_hits = scan_banned_token_hashes(raw_txt, BANNED_TOKEN_SHA256)
                require(not raw_hits, f"Forbidden hashed token ({raw_hits}) in PDF raw/Flate streams: {rel}")
                page_hits = scan_banned_token_hashes(page_txt, BANNED_TOKEN_SHA256)
                require(not page_hits, f"Forbidden hashed token ({page_hits}) in PDF /ToUnicode page text: {rel}")
                scanned_files += 1
            else:
                txt = p.read_bytes().decode("utf-8", errors="strict")
                for label, pat in banned:
                    require(pat.search(txt) is None, f"Forbidden marker ({label}) in text file {rel}")
                txt_hits = scan_banned_token_hashes(txt, BANNED_TOKEN_SHA256)
                require(not txt_hits, f"Forbidden hashed token ({txt_hits}) in text file {rel}")
                scanned_files += 1
        record("pos_bundle_hygiene_text_and_pdf", "positive", "bundle_hygiene", f"scanned={scanned_files}")

        # 2. Multi-digit indirect /Length PDF fixture controls
        payload = zlib.compress(b"BT /F1 12 Tf (Clean Mapk Test) Tj ET\n" * 6)
        orig_len = len(payload)
        require(orig_len >= 10, "Expected multi-digit compressed payload")
        def make_indirect_pdf(declared_len: int) -> bytes:
            body = bytearray(b"%PDF-1.4\n")
            for k in range(6):
                obj_id = 10 + k
                body += f"{obj_id} 0 obj\n<< /Filter /FlateDecode /Length 99 0 R >>\nstream\n".encode("ascii")
                body += payload + b"\nendstream\nendobj\n"
                body += f"{20 + k} 0 obj\n<< /Type /Page /Contents {obj_id} 0 R /Resources << >> >>\nendobj\n".encode("ascii")
            body += f"99 0 obj\n{declared_len}\nendobj\n%%EOF\n".encode("ascii")
            return bytes(body)
        extract_pdf_searchable_and_page_text(make_indirect_pdf(orig_len))
        record("pos_pdf_indirect_length_multidigit_valid", "positive", "pdf_fixture", f"len={orig_len}")
        bad_err = ""
        try:
            extract_pdf_searchable_and_page_text(make_indirect_pdf(orig_len + 9))
        except RuntimeError as exc:
            bad_err = str(exc)
        require(
            "Missing endstream after indirect /Length bytes" in bad_err,
            f"PDF indirect /Length wrong-length fixture did not emit expected diagnostic; got: {bad_err!r}",
        )
        record("neg_pdf_indirect_length_multidigit_wrong_len", "negative", "pdf_fixture", f"bad_len={orig_len + 9}")

        # 3. Pure zero-Mathlib Lean 4.36.0 source hygiene
        lean_files = sorted((root / "lean").rglob("*.lean"))
        require(len(lean_files) >= 5, f"Expected >= 5 Lean files, found {len(lean_files)}")
        lean_banned = [
            ("sorry", re.compile(r"\bsorry\b")),
            ("admit", re.compile(r"\badmit\b")),
            ("native_decide", re.compile(r"\bnative_decide\b")),
            ("Float", re.compile(r"\bFloat\b")),
            ("custom_axiom", re.compile(r"^\s*axiom\s+", re.MULTILINE)),
            ("unsafe", re.compile(r"\bunsafe\b")),
            ("partial", re.compile(r"\bpartial\b")),
            ("implemented_by", re.compile(r"implemented_by")),
            ("extern", re.compile(r"@\[extern")),
            ("Mathlib_import", re.compile(r"^\s*import\s+Mathlib\b", re.MULTILINE)),
        ]
        for lf in lean_files:
            txt = lf.read_text(encoding="utf-8")
            for lbl, pat in lean_banned:
                require(pat.search(txt) is None, f"Forbidden Lean token ({lbl}) in {lf.name}")
        # Also verify zero floats and zero bare asserts in C++17 and Python verifiers
        cpp_txt = cpp_verifier_src.read_text(encoding="utf-8")
        cpp_code = re.sub(r"//[^\n]*", "", cpp_txt)
        cpp_code = re.sub(r'"(?:\\.|[^"\\])*"', '""', cpp_code)
        require(re.search(r"\b(double|float)\b|<cmath>|\bassert\s*\(", cpp_code) is None,
                "Forbidden float/double/cmath/assert in C++17 verifier")
        py_txt = py_verifier.read_text(encoding="utf-8")
        require(re.search(r"^\s*assert\b|\bfloat\s*\(", py_txt, re.MULTILINE) is None,
                "Forbidden bare assert or float() in Python verifier")
        record("pos_lean_and_verifier_source_hygiene", "positive", "source_hygiene", f"lean_files={len(lean_files)}")

        # 4. Strict #print axioms parser controls (1 positive + 9 negative)
        ax_valid = tmp / "ax_valid.log"
        ax_valid.write_text(make_valid_axioms_text(), encoding="utf-8")
        res = run_cmd([py, "-O", "-B", str(check_axioms), str(ax_valid)])
        require(res.returncode == 0 and "AXIOMS_STRICT_OK" in res.stdout, f"Valid axioms check failed: {res.stderr}")
        record("pos_check_axioms_valid", "positive", "parser_fixture")

        ax_lines = make_valid_axioms_text().strip().split("\n")
        ax_cases = [
            ("neg_axioms_missing_theorem", "\n".join(ax_lines[:-1]) + "\n", "Missing expected theorem"),
            ("neg_axioms_forbidden_sorryAx", make_valid_axioms_text().replace("Quot.sound", "sorryAx", 1), "Forbidden axiom"),
            ("neg_axioms_forbidden_ofReduceBool", make_valid_axioms_text().replace("Quot.sound", "Lean.ofReduceBool", 1), "Forbidden axiom"),
            ("neg_axioms_unexpected_extra_theorem", make_valid_axioms_text() + "'MapkHopfCert.bogus_thm' does not depend on any axioms\n", "Unexpected extra theorem"),
            ("neg_axioms_duplicate_theorem", make_valid_axioms_text() + ax_lines[0] + "\n", "Duplicate theorem"),
            ("neg_axioms_malformed_line", make_valid_axioms_text() + "garbage line\n", "Unrecognized #print axioms line"),
            ("neg_axioms_bare_cr", make_valid_axioms_text().replace("\n", "\r\n", 1), "CR character forbidden"),
            ("neg_axioms_unicode_line_sep", make_valid_axioms_text() + "\u2028", "Forbidden line separator"),
            ("neg_axioms_empty_comma_entry", make_valid_axioms_text().replace("propext, Classical.choice", "propext, , Classical.choice", 1), "Empty comma-separated"),
        ]
        for cname, content, pat in ax_cases:
            f = tmp / f"{cname}.log"
            f.write_bytes(content.encode("utf-8"))
            r = run_cmd([py, "-O", "-B", str(check_axioms), str(f)])
            require_rejected_with(r, pat, cname)
            record(cname, "negative", "parser_fixture")

        # 5. Kernel count decomposition controls (1 positive + 3 negative)
        nd_ok = tmp / "nd_ok.log"; na_ok = tmp / "na_ok.log"; cr_ok = tmp / "cr_ok.log"
        nd_ok.write_text("NDJSON_STRUCTURAL_EXPORT_OK: unique_decls=2024, top_level=1842, ctors=96, recs=82, quots=4\n", encoding="utf-8")
        na_ok.write_text("Checked 2024 declarations with no errors\n", encoding="utf-8")
        cr_ok.write_text("con-ron: accepted 1842 declarations (--verified)\n", encoding="utf-8")
        r = run_cmd([str(verify_lean), "--check-kernel-counts", str(nd_ok), str(na_ok), str(cr_ok)])
        require(r.returncode == 0 and "KERNEL_COUNT_DECOMPOSITION_OK" in r.stdout, f"Kernel count valid failed: {r.stderr}")
        record("pos_kernel_counts_valid", "positive", "kernel_count_fixture")

        na_bad = tmp / "na_bad.log"; na_bad.write_text("Checked 2023 declarations\n", encoding="utf-8")
        require_rejected_with(run_cmd([str(verify_lean), "--check-kernel-counts", str(nd_ok), str(na_bad), str(cr_ok)]),
                              "KERNEL_COUNT_MISMATCH", "neg_kernel_counts_nanoda_mismatch")
        record("neg_kernel_counts_nanoda_mismatch", "negative", "kernel_count_fixture")

        cr_bad = tmp / "cr_bad.log"; cr_bad.write_text("con-ron: accepted 1840 declarations\n", encoding="utf-8")
        require_rejected_with(run_cmd([str(verify_lean), "--check-kernel-counts", str(nd_ok), str(na_ok), str(cr_bad)]),
                              "KERNEL_COUNT_MISMATCH", "neg_kernel_counts_conron_mismatch")
        record("neg_kernel_counts_conron_mismatch", "negative", "kernel_count_fixture")

        nd_bad = tmp / "nd_bad.log"
        nd_bad.write_text("NDJSON_STRUCTURAL_EXPORT_OK: unique_decls=2024, top_level=1842, ctors=95, recs=82, quots=4\n", encoding="utf-8")
        require_rejected_with(run_cmd([str(verify_lean), "--check-kernel-counts", str(nd_bad), str(na_ok), str(cr_ok)]),
                              "KERNEL_COUNT_DECOMPOSITION_MISMATCH", "neg_kernel_counts_decomp_mismatch")
        record("neg_kernel_counts_decomp_mismatch", "negative", "kernel_count_fixture")

        # 6. NDJSON export parser controls (1 positive + 6 negative)
        target_thm = "MapkHopfCert.theorem4_global_no_pure_imag_eigenvalues"
        nd_valid_file = tmp / "valid.ndjson"
        write_ndjson(nd_valid_file, make_valid_ndjson_lines())
        r = run_cmd([py, "-O", "-B", str(check_ndjson), str(nd_valid_file), target_thm])
        require(r.returncode == 0 and "NDJSON_STRUCTURAL_EXPORT_OK" in r.stdout, f"Valid NDJSON failed: {r.stderr}")
        record("pos_check_ndjson_valid", "positive", "parser_fixture")

        # Missing target
        recs = [x for x in make_valid_ndjson_lines() if "thm" not in x]
        f = tmp / "nd_missing.ndjson"; write_ndjson(f, recs)
        require_rejected_with(run_cmd([py, "-O", "-B", str(check_ndjson), str(f), target_thm]), "Missing target", "neg_ndjson_missing_target")
        record("neg_ndjson_missing_target", "negative", "parser_fixture")

        # Forbidden axiom
        recs = make_valid_ndjson_lines()
        recs.append({"in": 8, "str": {"pre": 0, "str": "sorryAx"}})
        recs.append({"axiom": {"name": 8, "levelParams": [], "type": 0, "isUnsafe": False}})
        f = tmp / "nd_badax.ndjson"; write_ndjson(f, recs)
        require_rejected_with(run_cmd([py, "-O", "-B", str(check_ndjson), str(f), target_thm]), "Unpermitted axioms", "neg_ndjson_forbidden_axiom")
        record("neg_ndjson_forbidden_axiom", "negative", "parser_fixture")

        # Duplicate decl
        recs = make_valid_ndjson_lines()
        recs.append(recs[-1])
        f = tmp / "nd_dup.ndjson"; write_ndjson(f, recs)
        require_rejected_with(run_cmd([py, "-O", "-B", str(check_ndjson), str(f), target_thm]), "Duplicate", "neg_ndjson_duplicate_decl")
        record("neg_ndjson_duplicate_decl", "negative", "parser_fixture")

        # Dotted spoof (flat single-component name with dot instead of hierarchical Name tuple)
        recs = make_valid_ndjson_lines()[:-2]
        recs.append({"in": 47, "str": {"pre": 0, "str": target_thm}})
        recs.append({"thm": {"name": 47, "levelParams": [], "type": 2, "value": 3, "all": [47]}})
        f = tmp / "nd_spoof.ndjson"; write_ndjson(f, recs)
        require_rejected_with(run_cmd([py, "-O", "-B", str(check_ndjson), str(f), target_thm]), "Missing target|dot", "neg_ndjson_dotted_spoof")
        record("neg_ndjson_dotted_spoof", "negative", "parser_fixture")

        # Bare CR
        f = tmp / "nd_cr.ndjson"
        f.write_bytes(nd_valid_file.read_bytes().replace(b"\n", b"\r", 1))
        require_rejected_with(run_cmd([py, "-O", "-B", str(check_ndjson), str(f), target_thm]), "CR|carriage|JSON|Extra data|line", "neg_ndjson_bare_cr")
        record("neg_ndjson_bare_cr", "negative", "parser_fixture")

        # Missing meta
        recs = make_valid_ndjson_lines()[1:]
        f = tmp / "nd_nometa.ndjson"; write_ndjson(f, recs)
        require_rejected_with(run_cmd([py, "-O", "-B", str(check_ndjson), str(f), target_thm]), "meta", "neg_ndjson_missing_meta")
        record("neg_ndjson_missing_meta", "negative", "parser_fixture")

        # 7. Compile ASan/UBSan C++17 verifier and run adversarial mutation controls across BOTH Python and C++17!
        cpp_san = tmp / "verify_mapk_san"
        rc_comp = run_cmd([
            cxx, "-std=c++17", "-O1", "-fsanitize=address,undefined",
            "-fno-sanitize-recover=all", "-fno-omit-frame-pointer",
            "-Wall", "-Wextra", "-Werror", "-pthread",
            str(cpp_verifier_src), "-o", str(cpp_san),
        ])
        require(rc_comp.returncode == 0, f"ASan/UBSan compile failed: {rc_comp.stderr}")
        record("pos_cpp17_asan_ubsan_compile", "positive", "real_verifier")

        # Fast-failing mathematical mutations run on BOTH Python AND ASan/UBSan C++17 (16 executions: 8 mutations x 2 verifiers)
        fast_mutations = [
            ("mutated_stoich_N_kernel", "N 0 0 0\n", r"N\*E = 0|kernel"),
            ("mutated_stoich_N_conserv", "N 5 0 2\n", r"N\*E = 0|W\*N = 0"),
            ("mutated_reactant_B_sym", "B 0 0 2\n", "Involution symmetry of B"),
            ("mutated_extreme_ray_E_neg", "E 0 2 -1\n", r"N\*E = 0|negative entry"),
            ("mutated_extreme_ray_E_sym", "E 8 2 2\n", r"N\*E = 0|Involution symmetry of E"),
            ("sign_flipped_a6", "A6_SIGN -1\n", "a6_tilde|factorization|neg|Faddeev-LeVerrier"),
            ("unknown_tamper_directive", "BOGUS_DIRECTIVE 123\n", "Unknown tamper directive"),
            ("malformed_tamper_entry", "N 0 0\n", "Malformed N"),
        ]
        for tag, spec_txt, diag_pat in fast_mutations:
            sf = tmp / f"tamper_{tag}.txt"
            sf.write_text(spec_txt, encoding="utf-8")
            r_py = run_cmd([py, "-O", "-B", str(py_verifier), "--tamper-spec", str(sf)], timeout=60)
            require_rejected_with(r_py, diag_pat, f"neg_py_{tag}")
            record(f"neg_py_{tag}", "negative", "real_verifier_mutation")

            r_cpp = run_cmd([str(cpp_san), "--mode", "fast", "--threads", "4", "--tamper-spec", str(sf)], timeout=90)
            require_rejected_with(r_cpp, diag_pat, f"neg_cpp_{tag}")
            record(f"neg_cpp_{tag}", "negative", "real_verifier_mutation")

        # Cone-3 AM-GM adversarial mutations (tested on ASan/UBSan C++17 --mode fast AND Python --only-cone3-amgm)
        amgm_mutations = [
            ("violated_amgm_discriminant", "AMGM_DISC_SLACK 1\n", r"4\*a\*b >= c\^2|discriminant"),
            ("double_counted_amgm_donor", "AMGM_SKIP_DONOR_SUB 1\n", "conservation|double-counting"),
        ]
        for tag, spec_txt, diag_pat in amgm_mutations:
            sf = tmp / f"tamper_{tag}.txt"
            sf.write_text(spec_txt, encoding="utf-8")
            r_cpp = run_cmd([str(cpp_san), "--mode", "fast", "--threads", "4", "--tamper-spec", str(sf)], timeout=180)
            require_rejected_with(r_cpp, diag_pat, f"neg_cpp_{tag}")
            record(f"neg_cpp_{tag}", "negative", "real_amgm_mutation")

            r_py = run_cmd([py, "-O", "-B", str(py_verifier), "--only-cone3-amgm", "--tamper-spec", str(sf)], timeout=180)
            require_rejected_with(r_py, diag_pat, f"neg_py_{tag}")
            record(f"neg_py_{tag}", "negative", "real_amgm_mutation")

        # Real Layer 2 receipt-verification gate controls (1 positive + 4 negative)
        rec_dir = root / "receipts" / "verifiers"
        rec_py = rec_dir / "python_exact_summary.json"
        rec_cf = rec_dir / "cpp17_fast_summary.json"
        rec_cfull = rec_dir / "cpp17_full_summary.json"

        r_rec_ok = run_cmd([str(verify_all), "--check-receipts-only", str(rec_py), str(rec_cf), str(rec_cfull)])
        require(
            r_rec_ok.returncode == 0 and "LAYER2C_CROSS_VERIFIER_SHA256_MATCH_ALL_4_CONES: PASS" in r_rec_ok.stdout,
            f"Valid archived receipts rejected by receipt gate: {r_rec_ok.stderr}",
        )
        record("pos_receipt_gate_valid", "positive", "receipt_integrity")

        for rec_idx, rec_name in enumerate(("python_exact_summary.json", "cpp17_fast_summary.json", "cpp17_full_summary.json")):
            orig_b = (rec_dir / rec_name).read_bytes()
            mut_b = orig_b.replace(b'"certified": true', b'"certified": false', 1)
            require(mut_b != orig_b, f"Could not mutate receipt {rec_name}")
            mut_path = tmp / f"tampered_{rec_name}"
            mut_path.write_bytes(mut_b)
            args_rec = [str(rec_py), str(rec_cf), str(rec_cfull)]
            args_rec[rec_idx] = str(mut_path)
            require_rejected_with(
                run_cmd([str(verify_all), "--check-receipts-only", *args_rec]),
                "certified flag is not True",
                f"neg_tampered_receipt_{rec_name}",
            )
            record(f"neg_tampered_receipt_{rec_name.replace('.', '_')}", "negative", "receipt_integrity")

        # Also confirm receipt gate catches a mutated N4 slice count (guards Table 1 counts 4, 7, 9, 10)
        mut_n4_b = rec_cf.read_bytes().replace(
            b'"H2": {"slices": 52, "terms": 2050, "neg": 0, "n4_slices": 4',
            b'"H2": {"slices": 52, "terms": 2050, "neg": 0, "n4_slices": 5',
            1,
        )
        require(mut_n4_b != rec_cf.read_bytes(), "Could not mutate H2 n4_slices in cpp17_fast_summary.json")
        mut_n4_path = tmp / "tampered_n4_fast.json"
        mut_n4_path.write_bytes(mut_n4_b)
        require_rejected_with(
            run_cmd([str(verify_all), "--check-receipts-only", str(rec_py), str(mut_n4_path), str(rec_cfull)]),
            "N4 slice count mismatch|H2..K4 mismatch",
            "neg_tampered_receipt_n4_slice_count",
        )
        record("neg_tampered_receipt_n4_slice_count", "negative", "receipt_integrity")

        # Confirm receipt gate catches a mutated raw_h5_monomials count in cpp17_full_summary.json
        mut_raw_b = rec_cfull.read_bytes().replace(
            b'"raw_h5_monomials": 322804090',
            b'"raw_h5_monomials": 322804091',
            1,
        )
        require(mut_raw_b != rec_cfull.read_bytes(), "Could not mutate raw_h5_monomials in cpp17_full_summary.json")
        mut_raw_path = tmp / "tampered_raw_h5_full.json"
        mut_raw_path.write_bytes(mut_raw_b)
        require_rejected_with(
            run_cmd([str(verify_all), "--check-receipts-only", str(rec_py), str(rec_cf), str(mut_raw_path)]),
            "raw_h5_summary|raw_h5_monomials",
            "neg_tampered_receipt_raw_h5_monomials",
        )
        record("neg_tampered_receipt_raw_h5_monomials", "negative", "receipt_integrity")

        # Confirm Python Layer-2 verifier rejects a mutated Lean NetworkSpec.lean def a6Tilde
        lean_spec_orig = (root / "lean" / "MapkHopfCert" / "NetworkSpec.lean").read_text(encoding="utf-8")
        lean_spec_mut = lean_spec_orig.replace("natCastK 2 *ᶠ (s1 *ᶠ s2 *ᶠ k *ᶠ ks0 *ᶠ fs2 *ᶠ fs1)",
                                               "natCastK 3 *ᶠ (s1 *ᶠ s2 *ᶠ k *ᶠ ks0 *ᶠ fs2 *ᶠ fs1)", 1)
        require(lean_spec_mut != lean_spec_orig, "Could not mutate NetworkSpec.lean def a6Tilde")
        lean_spec_mut_path = tmp / "NetworkSpec_mutated.lean"
        lean_spec_mut_path.write_text(lean_spec_mut, encoding="utf-8")
        require_rejected_with(
            run_cmd([py, "-O", "-B", str(py_verifier), "--lean-network-spec", str(lean_spec_mut_path)], timeout=60),
            "does not match Lean source def a6Tilde",
            "neg_py_tampered_lean_a6Tilde",
        )
        record("neg_py_tampered_lean_a6Tilde", "negative", "real_verifier_mutation")

        # 8. Manifest security controls (17 controls matching full hardened verify_all.sh)
        mdir_ok = build_valid_manifest_dir(tmp / "m_valid")
        r = run_cmd([str(verify_all), "--check-manifest-only", str(mdir_ok)])
        require(r.returncode == 0 and "MANIFEST_EXACT_INVENTORY_OK" in r.stdout, f"Valid manifest failed: {r.stderr}")
        record("pos_manifest_valid", "positive", "manifest_fixture")

        # Missing file
        d = build_valid_manifest_dir(tmp / "m_missing"); (d / "alpha.txt").unlink()
        require_rejected_with(run_cmd([str(verify_all), "--check-manifest-only", str(d)]), "inventory mismatch", "neg_manifest_missing_file")
        record("neg_manifest_missing_file", "negative", "manifest_fixture")

        # Unlisted extra file
        d = build_valid_manifest_dir(tmp / "m_extra"); (d / "extra.txt").write_bytes(b"sneaky\n")
        require_rejected_with(run_cmd([str(verify_all), "--check-manifest-only", str(d)]), "inventory mismatch", "neg_manifest_unlisted_extra_file")
        record("neg_manifest_unlisted_extra_file", "negative", "manifest_fixture")

        # Corrupted byte
        d = build_valid_manifest_dir(tmp / "m_corrupt"); (d / "alpha.txt").write_bytes(b"alpha-corrupt\n")
        require_rejected_with(run_cmd([str(verify_all), "--check-manifest-only", str(d)]), "SHA-256 verification FAILED", "neg_manifest_corrupted_byte")
        record("neg_manifest_corrupted_byte", "negative", "manifest_fixture")

        # CRLF
        d = build_valid_manifest_dir(tmp / "m_crlf")
        (d / "MANIFEST.sha256").write_bytes((d / "MANIFEST.sha256").read_bytes().replace(b"\n", b"\r\n"))
        require_rejected_with(run_cmd([str(verify_all), "--check-manifest-only", str(d)]), "CR character forbidden", "neg_manifest_crlf")
        record("neg_manifest_crlf_line_ending", "negative", "manifest_fixture")

        # Unsorted
        d = build_valid_manifest_dir(tmp / "m_unsorted")
        lns = (d / "MANIFEST.sha256").read_text(encoding="utf-8").strip().split("\n")
        (d / "MANIFEST.sha256").write_bytes(("\n".join(reversed(lns)) + "\n").encode("utf-8"))
        require_rejected_with(run_cmd([str(verify_all), "--check-manifest-only", str(d)]), "not canonically sorted", "neg_manifest_unsorted")
        record("neg_manifest_unsorted_entries", "negative", "manifest_fixture")

        # Symlink same hash
        d = build_valid_manifest_dir(tmp / "m_symlink")
        ext = tmp / "ext_alpha.txt"; ext.write_bytes(b"alpha-content\n")
        (d / "alpha.txt").unlink(); os.symlink(ext, d / "alpha.txt")
        require_rejected_with(run_cmd([str(verify_all), "--check-manifest-only", str(d)]), "symlink", "neg_manifest_symlink")
        record("neg_manifest_symlink_same_hash", "negative", "manifest_fixture")

        # FIFO named pipe
        d = build_valid_manifest_dir(tmp / "m_fifo")
        os.mkfifo(d / "pipe.fifo")
        require_rejected_with(run_cmd([str(verify_all), "--check-manifest-only", str(d)]), "non-regular file", "neg_manifest_fifo")
        record("neg_manifest_fifo_named_pipe", "negative", "manifest_fixture")

        # Empty dir
        d = build_valid_manifest_dir(tmp / "m_emptydir"); (d / "empty_sub").mkdir()
        require_rejected_with(run_cmd([str(verify_all), "--check-manifest-only", str(d)]), "Unexpected empty", "neg_manifest_empty_dir")
        record("neg_manifest_unexpected_empty_dir", "negative", "manifest_fixture")

        # World-writable mode
        d = build_valid_manifest_dir(tmp / "m_ww"); os.chmod(d / "alpha.txt", 0o666)
        require_rejected_with(run_cmd([str(verify_all), "--check-manifest-only", str(d)]), "Unsafe world-writable", "neg_manifest_world_writable")
        record("neg_manifest_world_writable_mode", "negative", "manifest_fixture")

        # Nested manifest
        d = build_valid_manifest_dir(tmp / "m_nested")
        (d / "sub" / "extra.sha256").write_bytes(b"x\n")
        entries = []
        for rel in sorted(["alpha.txt", "sub/beta.txt", "sub/extra.sha256"]):
            entries.append(f"{sha256_bytes((d / rel).read_bytes())}  {rel}")
        (d / "MANIFEST.sha256").write_bytes(("\n".join(entries) + "\n").encode("utf-8"))
        require_rejected_with(run_cmd([str(verify_all), "--check-manifest-only", str(d)]), "nested SHA/manifest", "neg_manifest_nested")
        record("neg_manifest_nested_manifest", "negative", "manifest_fixture")

        # Exact 9,999,999 vs 10,000,000 byte limit
        def build_sized_dir(dest: pathlib.Path, target_total: int) -> pathlib.Path:
            dest.mkdir(parents=True)
            dummy_line = "0" * 64 + "  payload.bin\n"
            m_len = len(dummy_line.encode("utf-8"))
            p_len = target_total - m_len
            (dest / "payload.bin").write_bytes(b"A" * p_len)
            dig = sha256_bytes((dest / "payload.bin").read_bytes())
            (dest / "MANIFEST.sha256").write_bytes(f"{dig}  payload.bin\n".encode("utf-8"))
            return dest

        d_999 = build_sized_dir(tmp / "m_9999999", 9_999_999)
        r = run_cmd([str(verify_all), "--check-manifest-only", str(d_999)])
        require(r.returncode == 0 and "9999999 bytes" in r.stdout, f"9,999,999-byte manifest failed: {r.stderr}")
        record("pos_manifest_size_limit_9999999_bytes", "positive", "manifest_fixture", "exact=9999999")

        d_10m = build_sized_dir(tmp / "m_10000000", 10_000_000)
        require_rejected_with(run_cmd([str(verify_all), "--check-manifest-only", str(d_10m)]), "10,000,000-byte limit", "neg_manifest_10m")
        record("neg_manifest_size_limit_10000000_bytes", "negative", "manifest_fixture", "exact=10000000")

        # Anchor checks (valid, blank, malformed, wrong)
        good_anchor = sha256_bytes((mdir_ok / "MANIFEST.sha256").read_bytes())
        r = run_cmd([str(verify_all), "--check-manifest-only", str(mdir_ok)], env=clean_env_without_anchor({"EXPECTED_MANIFEST_SHA256": good_anchor}))
        require(r.returncode == 0 and "anchored=yes" in r.stdout, f"Valid anchor failed: {r.stderr}")
        record("pos_manifest_valid_anchor", "positive", "manifest_fixture")

        require_rejected_with(run_cmd([str(verify_all), "--check-manifest-only", str(mdir_ok)], env=clean_env_without_anchor({"EXPECTED_MANIFEST_SHA256": ""})),
                              "Malformed EXPECTED_MANIFEST_SHA256", "neg_manifest_blank_anchor")
        record("neg_manifest_blank_anchor", "negative", "manifest_fixture")

        require_rejected_with(run_cmd([str(verify_all), "--check-manifest-only", str(mdir_ok)], env=clean_env_without_anchor({"EXPECTED_MANIFEST_SHA256": "not-hex"})),
                              "Malformed EXPECTED_MANIFEST_SHA256", "neg_manifest_malformed_anchor")
        record("neg_manifest_malformed_anchor", "negative", "manifest_fixture")

        wrong_anchor = ("0" if good_anchor[0] != "0" else "1") + good_anchor[1:]
        require_rejected_with(run_cmd([str(verify_all), "--check-manifest-only", str(mdir_ok)], env=clean_env_without_anchor({"EXPECTED_MANIFEST_SHA256": wrong_anchor})),
                              "anchor mismatch", "neg_manifest_wrong_anchor")
        record("neg_manifest_wrong_anchor", "negative", "manifest_fixture")

    pos_n = sum(1 for c in controls if c["kind"] == "positive")
    neg_n = sum(1 for c in controls if c["kind"] == "negative")
    category_counts = {}
    for c in controls:
        category_counts[c["category"]] = category_counts.get(c["category"], 0) + 1
    require(
        category_counts.get("manifest_fixture") == 17,
        f"Unexpected manifest_fixture control count: {category_counts.get('manifest_fixture')}",
    )
    summary = {
        "total_controls": len(controls),
        "positive_controls": pos_n,
        "negative_controls": neg_n,
        "category_counts": category_counts,
        "all_passed": True,
        "controls": controls,
    }
    if args.out_json:
        pathlib.Path(args.out_json).write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"TAMPER_SUITE_PASS: {len(controls)}/{len(controls)} controls passed ({pos_n} positive, {neg_n} negative)")


if __name__ == "__main__":
    main()
