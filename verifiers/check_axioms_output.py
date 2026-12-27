#!/usr/bin/env python3
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
"""Strict #print axioms parser: enforces exact 38-theorem coverage, no duplicates,
strict LF-only framing (rejects bare CR and Unicode line separators), rejects empty
comma-separated axiom entries, and enforces allowlist <= {propext, Classical.choice, Quot.sound}."""
import re
import sys

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_LINE_SEPS = ("\r", "\u2028", "\u2029", "\x85", "\x0b", "\x0c")

EXPECTED_THEOREMS = [
    "MapkHopfCert.ratq_ordered_field_witness",
    "MapkHopfCert.sigmaH_involutive",
    "MapkHopfCert.sigmaH_preserves_pos",
    "MapkHopfCert.four_cones_cover_pos_orthant",
    "MapkHopfCert.cone_symmetry_reduction",
    "MapkHopfCert.cone1a_param_sound",
    "MapkHopfCert.cone1b_param_sound",
    "MapkHopfCert.cone2_param_sound",
    "MapkHopfCert.cone3_param_sound",
    "MapkHopfCert.pure_imag_factor_H2",
    "MapkHopfCert.pure_imag_factor_H3",
    "MapkHopfCert.pure_imag_factor_M4",
    "MapkHopfCert.pure_imag_factor_H4",
    "MapkHopfCert.pure_imag_factor_K4",
    "MapkHopfCert.pure_imag_factor_H5_zero",
    "MapkHopfCert.no_pure_imag_root_of_hurwitz",
    "MapkHopfCert.no_zero_hopf_of_hurwitz",
    "MapkHopfCert.amgm_square_nonneg",
    "MapkHopfCert.amgm_slice_shift_sound",
    "MapkHopfCert.psatz_nonneg_of_identity",
    "MapkHopfCert.psatz_pos_of_strict_remainder",
    "MapkHopfCert.sum_slices_strict_pos",
    "MapkHopfCert.amgm_psatz_total_strict_pos",
    "MapkHopfCert.network_stoich_kernel_NE_zero",
    "MapkHopfCert.network_conservation_WN_zero",
    "MapkHopfCert.network_E_nonneg",
    "MapkHopfCert.permSp_invol",
    "MapkHopfCert.permRx_invol",
    "MapkHopfCert.permRay_invol",
    "MapkHopfCert.network_involution_N_equiv",
    "MapkHopfCert.network_involution_B_equiv",
    "MapkHopfCert.network_involution_E_equiv",
    "MapkHopfCert.reactionFlux_involution_equiv",
    "MapkHopfCert.jacobian_involution_conjugacy",
    "MapkHopfCert.a6_flux_factor_pos",
    "MapkHopfCert.a6_flux_factor_involution",
    "MapkHopfCert.a6_tilde_cone1a_pos",
    "MapkHopfCert.theorem4_global_no_pure_imag_eigenvalues",
]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def check_axioms_bytes(raw_bytes: bytes) -> int:
    require(b"\r" not in raw_bytes, "CR character forbidden in #print axioms output")
    text = raw_bytes.decode("utf-8")
    for ch in FORBIDDEN_LINE_SEPS:
        require(ch not in text, f"Forbidden line separator {ch!r} in #print axioms output")
    raw_lines = text.split("\n")
    lines = [ln.strip() for ln in raw_lines if ln.strip() != ""]
    require(len(lines) > 0, "Empty #print axioms output")

    pat_deps = re.compile(r"^'([A-Za-z0-9_.]+)' depends on axioms: \[([^\]]*)\]$")
    pat_none = re.compile(r"^'([A-Za-z0-9_.]+)' does not depend on any axioms$")

    seen = {}
    for ln in lines:
        m1 = pat_deps.match(ln)
        m2 = pat_none.match(ln)
        require(m1 is not None or m2 is not None, f"Unrecognized #print axioms line: {ln!r}")
        if m1 is not None:
            thm = m1.group(1)
            raw_ax = m1.group(2)
            require(raw_ax.strip() != "", f"Empty axiom brackets in 'depends on axioms' line for {thm}")
            parts = raw_ax.split(",")
            axioms = []
            for part in parts:
                tok = part.strip()
                require(tok != "", f"Empty comma-separated axiom entry for {thm}: {raw_ax!r}")
                axioms.append(tok)
            require(len(axioms) == len(set(axioms)), f"Duplicate axioms in line for {thm}: {axioms}")
            bad = sorted(set(axioms) - ALLOWED_AXIOMS)
            require(not bad, f"Forbidden axiom(s) for {thm}: {bad}")
        else:
            thm = m2.group(1)
            axioms = []
        require(thm not in seen, f"Duplicate theorem entry in #print axioms output: {thm}")
        seen[thm] = axioms

    expected_set = set(EXPECTED_THEOREMS)
    seen_set = set(seen.keys())
    missing = sorted(expected_set - seen_set)
    extra = sorted(seen_set - expected_set)
    require(not missing, f"Missing expected theorem(s) in #print axioms output: {missing}")
    require(not extra, f"Unexpected extra theorem(s) in #print axioms output: {extra}")
    return len(seen)


def main() -> None:
    if len(sys.argv) != 2:
        raise RuntimeError("Usage: check_axioms_output.py <axioms_log_path>")
    raw_bytes = open(sys.argv[1], "rb").read()
    n = check_axioms_bytes(raw_bytes)
    print(f"AXIOMS_STRICT_OK: {n}/{len(EXPECTED_THEOREMS)} theorems verified, all <= {{propext, Classical.choice, Quot.sound}}")


if __name__ == "__main__":
    main()
