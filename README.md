# Machine-Checked Exact-Integer and Lean 4 Certification of Absence of Hopf Bifurcations in the Four-Intermediate Dual Phosphorylation (MAPK) Network

**Author:** Anders Houlberg (Ainders Math Lab, Copenhagen, Denmark; ORCID `0009-0001-5943-3957`)  
**Release Date:** 2026-12-27  
**License:** MIT (`LICENSE`)

## Overview and Relation to Prior Work

For the canonical 12-reaction reversible sequential and distributive dual-site phosphorylation network with four enzyme–substrate intermediates (Network (1) of Feliu and Kaihnsa, *Studies in Applied Mathematics*, 157(3):e70268, 2026; `arXiv:2405.16179`):

- **Conradi, Feliu, and Mincheva (*Math. Biosci. Eng.*, 17(1):494–513, 2020, p. 507) & Feliu and Kaihnsa (`arXiv:2405.16179`, p. 2 & Section 4):** Conradi, Feliu, and Mincheva introduced linear shift substitutions of the form `h_i = h_j + v_i` in this research program. Feliu and Kaihnsa stated that the lower Hurwitz determinants `det(H_1), ..., det(H_4)` have only positive coefficients for Network (1), applied these linear shift substitutions (including the `KS_0 >= K, FS_2 >= F` case matching our Cone 1a) and `l = 0` reverse-flux reductions to the three-intermediate networks `G_1` and `G_2`, and noted that direct symbolic analysis of Network (1) is computationally prohibitive.
- **Nicola Vassena (`arXiv:2608.27081`, v1 Aug 27 2026, v2 Sep 14 2026):** Proved that Hopf bifurcations can occur under general parameter-rich kinetics whereas no nonzero purely imaginary eigenvalues—and hence no Hopf bifurcations—occur under strictly positive mass-action rates (`kappa_1, ..., kappa_12 > 0`, Theorem 5.8). Using ratio variables between reaction-rate partial derivatives, Vassena established strict positivity of `Delta_1, Delta_2, Delta_3 > 0` (Proposition 4.2), strict positivity of the auxiliary polynomial `T_tilde* > 0` and hence `T > 0` (Proposition 5.4), `Delta_4 > 0` (Proposition 5.6), the necessary condition `c_6 > 0` (Lemma 5.7), and strict positivity `Delta_5 > 0` on `c_6 > 0` (Lemma 4.4), with an AI-assisted positivity certificate checked via exact integer arithmetic stored in MATLAB doubles with runtime range checks. Note that Vassena's equation (4.11), `P_6 Delta_5 = (N_6 P_5 - N_5 P_6) Delta_4 + c_6 (T + N_5 B_2^+)`, together with Propositions 4.2, 5.4, and 5.6 also implies `Delta_5 > 0` immediately at `c_6 = 0` and by continuity extends to the closed reverse-rate faces (where `P_6`, `N_6 P_5 - N_5 P_6`, `Delta_3`, and the cleared positive expansion in Proposition 5.6 retain strictly positive surviving terms on the fully irreversible face), beyond the strictly positive rate scope explicitly stated in Theorem 5.8.

This self-contained MIT-licensed release provides an **independent, open-source, zero-float exact-integer and pure Lean 4.36.0 machine-checked certification** for Network (1) and simultaneously for all `2^4 = 16` reversibility subnetworks (`l_3, ..., l_6 >= 0`, down to the 8-reaction irreversible core `N_4`). Complementing Feliu–Kaihnsa and Vassena, our specific contributions are:

1. **Independent direct convex-flux construction without ratio variables:** Works directly in Clarke's convex flux coordinates `(h, l)` modulo the involution `sigma` via a 4-cone Positivstellensatz engine with multiplier exponent `k_L <= 2` (quartic multipliers `D_2, D_4`, giving slice identities of total species degree at most `23`) paired with `2,658` nonnegative integer AM–GM trinomials (`4*a*b >= c^2`; `2,068` strict, `590` equalities) touching `64` Cone-3 boundary slices with zero double-counting and zero `N_4` overlap.
2. **Explicit direct boundary certificates covering all `2^4 = 16` reversibility subnetworks and `a_6 >= 0`:** Directly certifies nonnegativity of all `6,348` flux slices in all 4 cones (`25,392` slice certifications) together with strictly positive surviving `N_4` core slices on every closed cone face, directly proving `det(H_5)(h, l) > 0` on `a_6_tilde(h) >= 0` (including the singular reduced-Jacobian locus `a_6 = 0`) and excluding all nonzero purely imaginary eigenvalue pairs across all 16 subnetworks without continuity or perturbation arguments.
3. **Exact monomial and slice counts (including `K_4` and raw `det(H_5)`):** Independently certifies global coefficientwise positivity in `(h, l)` of `a_1, ..., a_4`, `H_2` (`2,050` terms, `4` `N_4` slices), `H_3` (`196,405` terms, `7` `N_4` slices), `H_4` (`11,753,259` terms, `9` `N_4` slices), and the cofactor `K_4` (`5,692,814` terms, `10` `N_4` slices), while computing the raw `det(H_5)` expansion and emitting its exact monomial counts (`6,348` slices, `322,804,090` monomials, `670,974` negative) in `cpp17_full_summary.json`.
4. **Open-source MIT zero-float 128-bit integer arithmetic & multi-prime Jacobian evaluation cross-checks:** Standalone zero-float 128-bit integer C++17 verification (`-O3` full sweep; `-O3` and ASan/UBSan fast mode) backed by a pure-Python stdlib cross-checker performing live parsing of Lean's `def a6Tilde`, `25` exact rational Faddeev–LeVerrier checks, 3-prime 61-bit modular evaluation cross-checks, all `2,658` integer AM–GM certificates, and `184/25,392` exact rational `det(H_5)` slices.
5. **Three-kernel pure Lean 4.36.0 algebraic infrastructure:** Mechanizes `38` named universal algebraic, covering, symmetry, AM–GM, Positivstellensatz, Hurwitz, and conditional bridge declarations checked by `lake --wfail build`, `leanchecker --fresh`, `nanoda_bin`, and `con-ron --verified`.

## Certified Results

1. **Theorem 1 (Exact Factorization of `a_6`):** `a_6(h, l) = l_1 l_2 (l_1 + l_3)(l_2 + l_4)(l_2 + l_5)(l_1 + l_6) * a_6_tilde(h)`, where `a_6_tilde(h)` is an explicit 25-monomial polynomial (`18` positive, `7` negative) independent of `l`, checked term-by-term against an embedded 25-term table in C++17 and via live parsing of `def a6Tilde` in `lean/MapkHopfCert/NetworkSpec.lean` in Python.
2. **Theorem 2 (Independent Machine-Checked Positivity of Lower Coefficients, `H_2..H_4`, and `K_4`):** Independently certifies (recovering the `H_1..H_4` positivity statement of Feliu–Kaihnsa p. 2 with explicit monomial and `N_4` slice counts, plus the `K_4` positivity result) that `a_1, a_2, a_3, a_4` and `H_2, H_3, H_4, K_4` have `0` negative monomials globally (`N_4` slice counts: `H_2 = 4`, `H_3 = 7`, `H_4 = 9`, `K_4 = 10`), and `a_5(h, l) > 0` strictly whenever `a_6_tilde(h) >= 0` across all 4 cones (multiplier exponent `k <= 1`).
3. **Theorem 3 (Four-Cone Positivstellensatz + AM–GM Certification of `det(H_5) > 0` on `a_6 >= 0`):** Partitioning `R_{>0}^9` into 4 exact linear cones modulo the kinase–phosphatase involution `sigma`, all `6,348` flux slices in every cone (`25,392` slice certifications in C++17 `--mode full`) are certified nonnegative on `a_6_tilde(h) >= 0`, and together with the `10` strictly positive surviving `N_4` irreversible-core slices yield strict positivity `det(H_5)(h, l) > 0` throughout `R_{>0}^9 x (R_{>0}^2 x R_{>=0}^4)`:
   - **Cone 1a** (`KS_0 >= K, FS_2 >= F`, using the shift substitution of Conradi–Feliu–Mincheva p. 507 / Feliu–Kaihnsa Section 4): `6,348 / 6,348` slices directly `0 NEG`.
   - **Cone 1b** (`K > KS_0, FS_2 >= F, S_2 >= S_0`): `6,348 / 6,348` slices directly `0 NEG`.
   - **Cone 2** (`K > KS_0, FS_2 >= F, S_0 > S_2`): `6,348 / 6,348` slices pass exact Positivstellensatz identities with multiplier exponent `k_L <= 2` using quartic `D_2` (`7` positive coefficients, strictly positive sum throughout Cone 2 with `6` terms surviving on `v_7 = 0`; histogram `k=0: 5,345`, `k=1: 252`, `k=2: 751`).
   - **Cone 3** (`K > KS_0, F > FS_2`): subtracting `2,658` nonnegative integer AM–GM trinomials (`4*a*b >= c^2`; `2,068` strict, `590` equalities; touching `64` boundary slices, `0` overlap with `N_4`, zero double-counting), all `6,348 / 6,348` shifted slices pass exact Positivstellensatz identities with multiplier exponent `k_L <= 2` using quartic `D_4` (`9` strictly positive terms; histogram `k=0: 4,354`, `k=1: 482`, `k=2: 1,512`).
4. **Theorem 4 (Absence of Purely Imaginary Eigenvalues & Hopf Bifurcations):** Using the exact degree-6 algebraic identities `H_4(p) = b_4 * H_3(p)` and `H_5(p) = 0` for any polynomial with a purely imaginary root pair `+-i*omega` (`omega != 0`), global positivity `H_3 > 0, H_4 > 0` forces `a_6 = omega^2 b_4 > 0`, contradicting Theorem 3 (`det(H_5) > 0`). Hence no positive steady state of Network (1) or any of its 16 reversibility subnetworks has any purely imaginary eigenvalue pair `+-i*omega`, precluding simple Hopf, zero-Hopf/fold-Hopf, and Hopf destabilization of any Hurwitz-stable steady state. (Global non-Hopf limit cycles remain outside the scope of local Jacobian analysis.)

## Exact Verifier Coverage

- **Primary C++17 verifier (`verifiers/verify_mapk_cpp.cpp`):** Zero-float `__int128` verifier checking **100% of all `25,392` cone slices** (`6,348` slices per cone), computing the raw `det(H_5)` expansion and emitting its exact monomial counts (`322,804,090` monomials, `670,974` negative), certifying global positivity of `a_1..a_4` and `H_2, H_3, H_4, K_4` (`11.75M` monomials for `H_4`), and verifying exact term-by-term agreement with an embedded 25-term `a6Tilde` table mirroring `NetworkSpec.lean`: **full 25,392-slice sweep under `-O3`; fast mode under both `-O3` and ASan/UBSan**.
- **Secondary Python verifier (`verifiers/verify_mapk_python.py`):** Pure Python stdlib arbitrary-precision `int`/`Fraction` cross-checker that verifies:
  - live symbolic parsing and expansion of `def a6Tilde` directly from `lean/MapkHopfCert/NetworkSpec.lean` against the Cauchy–Binet extracted `a_6_tilde` (matching C++17's canonical SHA-256 digest);
  - `25/25` exact rational `9x9` Jacobian Faddeev–LeVerrier characteristic polynomials spanning all `16` reversibility subnetworks;
  - **3-prime 61-bit modular evaluation cross-checks** (`mod p` for 3 distinct 61-bit primes) verifying at selected evaluation points across raw coordinates and all 4 cones that all `6,348` slices are non-empty and that their weighted sum agrees with `det(H_5)` (as well as `H_4` and `K_4`) computed directly from the `9x9` Jacobian;
  - exact `N_4` minor counts (`H_2 = 4`, `H_3 = 7`, `H_4 = 9`, `K_4 = 10`, all `0 NEG`); and
  - **`184 / 25,392` exact rational `det(H_5)` slices** (`40` `N_4` boundary slices = 100%, `64` Cone-3 AM–GM-touched slices = 100%, and `80` low-reversibility spot slices) plus **100% of the `2,658` nonnegative integer AM–GM trinomials**, matched bit-for-bit against C++17 on every canonical SHA-256 digest.

## Prerequisites and Tested Tool Versions

| Component | Tested Version / Requirement | Lookup / Override |
|---|---|---|
| Lean 4 toolchain (`lean`, `lake`, `leanchecker`) | `Lean 4.36.0` (`leanprover/lean4:v4.36.0`) | `$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin` or `LEAN_TOOLCHAIN_BIN` |
| `leanexport` | NDJSON format `3.1.0` (in Lean toolchain `bin/`) | `$LEAN_TOOLCHAIN_BIN/leanexport` |
| `nanoda_bin` | Independent Rust Lean 4 kernel (in Lean toolchain `bin/`) | `$LEAN_TOOLCHAIN_BIN/nanoda_bin` |
| `con-ron` | Independent verified Rust kernel (`--verified`, in toolchain `bin/`) | `$LEAN_TOOLCHAIN_BIN/con-ron` |
| C++17 compiler | `clang++` (tested Apple clang `21.0.0`) or `g++` with `-std=c++17`, `-pthread`, ASan/UBSan | `PATH` or `CXX_BIN` |
| Python | `Python 3.13` (tested `3.13.18`, stdlib only) | `PATH` or `PYTHON_BIN` |
| Tectonic TeX engine | `Tectonic 0.17.0` (`TZ=UTC SOURCE_DATE_EPOCH=1798329600`) | `PATH` or `TECTONIC_BIN` |

*Note on PDF bit-exactness:* `verify_all.sh` verifies both 2/2 internal determinism and bit-exact equality against the archived `paper/mapk_4intm_hopf_cert.pdf`. Bit-exact PDF byte equality depends on the TeX engine and TeX bundle version (`Tectonic 0.17.0` in the reference build); other Tectonic versions may produce mathematically identical PDFs with different embedded font/object bytes.

## Quick Verification

Run the complete read-only clean-room verification pipeline (manifest integrity, 3-kernel Lean 4.36.0 verification, C++17 full 25,392-slice & Python cross-check verifiers, adversarial tamper & hygiene suite, and 2/2 bit-exact deterministic Tectonic PDF build):

```bash
./verify_all.sh
```

To verify against a pinned manifest digest:

```bash
EXPECTED_MANIFEST_SHA256="<64-hex-sha256>" ./verify_all.sh
```

## Directory Structure

- `lean/` — Pure zero-Mathlib Lean 4.36.0 library (`MapkHopfCert`, 38 named theorems, conditional Theorem 4 bridge) and 3-kernel `verify_lean.sh`.
- `verifiers/` — Zero-float exact verifiers (`verify_mapk_cpp.cpp`, `verify_mapk_python.py`) plus strict Lean axiom and NDJSON checkers.
- `receipts/verifiers/` — Canonical deterministic JSON receipts (`cpp17_full_summary.json`, `cpp17_fast_summary.json`, `python_exact_summary.json`).
- `audit/` — 71-control adversarial tamper, receipt-gate, manifest security, and deep text/PDF hygiene suite (`tamper_suite.py`).
- `paper/` — Publication-grade manuscript source (`mapk_4intm_hopf_cert.tex`) and deterministically compiled PDF (`mapk_4intm_hopf_cert.pdf`).
- `MANIFEST.sha256` — Frozen canonical SHA-256 inventory of all release files.

## AI Assistance Disclosure

Frontier AI systems developed by **Google**, **OpenAI**, and **Anthropic** assisted in mathematical proof exploration, Lean 4 formalization, verifier engineering, and manuscript drafting. See `AUTHORS.md` for full authorship and verification-scope details.
