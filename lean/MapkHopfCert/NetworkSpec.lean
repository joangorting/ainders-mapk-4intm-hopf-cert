/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.

Exact stoichiometric matrix N (9x12), reactant matrix B (9x12), extreme flux-ray
matrix E (12x6), conservation matrix W (3x9), kinase-phosphatase involution
conjugacy J(sigma(h), sigma(l)) = P_sigma J(h, l) P_sigma^{-1}, exact flux factor
F(l) positivity across all 16 reversibility subnetworks, exact 25-monomial a6_tilde(h)
Cone 1a strict positivity, and end-to-end Theorem 4 bridge.
-/
import MapkHopfCert.OrderedField
import MapkHopfCert.LinearConeCover
import MapkHopfCert.HurwitzHopf

namespace MapkHopfCert

/-- Species indexing:
    0: S0, 1: S1, 2: S2, 3: K, 4: F, 5: KS0, 6: KS1, 7: FS2, 8: FS1.
    Reactions 0..11:
      0: S0 + K -> KS0      4: S2 + F -> FS2       8: KS0 -> S0 + K
      1: KS0 -> S1 + K      5: FS2 -> S1 + F       9: KS1 -> S1 + K
      2: S1 + K -> KS1      6: S1 + F -> FS1      10: FS2 -> S2 + F
      3: KS1 -> S2 + K      7: FS1 -> S0 + F      11: FS1 -> S1 + F
-/
def reactMatB (i : Fin 9) (j : Fin 12) : Int :=
  match i.val, j.val with
  | 0, 0 => 1
  | 1, 2 => 1
  | 1, 6 => 1
  | 2, 4 => 1
  | 3, 0 => 1
  | 3, 2 => 1
  | 4, 4 => 1
  | 4, 6 => 1
  | 5, 1 => 1
  | 5, 8 => 1
  | 6, 3 => 1
  | 6, 9 => 1
  | 7, 5 => 1
  | 7, 10 => 1
  | 8, 7 => 1
  | 8, 11 => 1
  | _, _ => 0

def prodMatP (i : Fin 9) (j : Fin 12) : Int :=
  match i.val, j.val with
  | 0, 7 => 1
  | 0, 8 => 1
  | 1, 1 => 1
  | 1, 5 => 1
  | 1, 9 => 1
  | 1, 11 => 1
  | 2, 3 => 1
  | 2, 10 => 1
  | 3, 1 => 1
  | 3, 3 => 1
  | 3, 8 => 1
  | 3, 9 => 1
  | 4, 5 => 1
  | 4, 7 => 1
  | 4, 10 => 1
  | 4, 11 => 1
  | 5, 0 => 1
  | 6, 2 => 1
  | 7, 4 => 1
  | 8, 6 => 1
  | _, _ => 0

/-- Exact 9x12 stoichiometric matrix N = P - B. -/
def stoichMatN (i : Fin 9) (j : Fin 12) : Int :=
  prodMatP i j - reactMatB i j

/-- Exact 12x6 extreme-ray matrix E spanning ker(N) intersect R_{>=0}^{12}. -/
def extremeMatE (j : Fin 12) (q : Fin 6) : Int :=
  match j.val, q.val with
  | 0, 0 => 1 | 0, 2 => 1
  | 1, 0 => 1
  | 2, 1 => 1 | 2, 3 => 1
  | 3, 1 => 1
  | 4, 1 => 1 | 4, 4 => 1
  | 5, 1 => 1
  | 6, 0 => 1 | 6, 5 => 1
  | 7, 0 => 1
  | 8, 2 => 1
  | 9, 3 => 1
  | 10, 4 => 1
  | 11, 5 => 1
  | _, _ => 0

/-- Exact 3x9 conservation law matrix W:
    row 0: S_tot = S0 + S1 + S2 + KS0 + KS1 + FS2 + FS1
    row 1: K_tot = K + KS0 + KS1
    row 2: F_tot = F + FS2 + FS1 -/
def conservMatW (c : Fin 3) (i : Fin 9) : Int :=
  match c.val, i.val with
  | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 1 | 0, 5 => 1 | 0, 6 => 1 | 0, 7 => 1 | 0, 8 => 1
  | 1, 3 => 1 | 1, 5 => 1 | 1, 6 => 1
  | 2, 4 => 1 | 2, 7 => 1 | 2, 8 => 1
  | _, _ => 0

def intSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => intSum n (fun i => f i.castSucc) + f (Fin.last n)

/-- Exact stoichiometric kernel verification: N * E = 0 across all 9 species and 6 extreme rays. -/
theorem network_stoich_kernel_NE_zero :
    ∀ (i : Fin 9) (q : Fin 6), intSum 12 (fun j => stoichMatN i j * extremeMatE j q) = 0 := by
  decide

/-- Exact conservation law verification: W * N = 0 across all 3 conservation laws and 12 reactions. -/
theorem network_conservation_WN_zero :
    ∀ (c : Fin 3) (j : Fin 12), intSum 9 (fun i => conservMatW c i * stoichMatN i j) = 0 := by
  decide

/-- Nonnegativity of all 72 entries of the extreme-ray matrix E. -/
theorem network_E_nonneg : ∀ (j : Fin 12) (q : Fin 6), 0 ≤ extremeMatE j q := by
  decide

/-- Involution permutation on species: (S0<->S2, S1<->S1, K<->F, KS0<->FS2, KS1<->FS1). -/
def permSp (i : Fin 9) : Fin 9 :=
  match i.val with
  | 0 => ⟨2, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨0, by decide⟩
  | 3 => ⟨4, by decide⟩
  | 4 => ⟨3, by decide⟩
  | 5 => ⟨7, by decide⟩
  | 6 => ⟨8, by decide⟩
  | 7 => ⟨5, by decide⟩
  | _ => ⟨6, by decide⟩

/-- Involution permutation on reactions:
    (0<->4, 1<->5, 2<->6, 3<->7, 8<->10, 9<->11). -/
def permRx (j : Fin 12) : Fin 12 :=
  match j.val with
  | 0 => ⟨4, by decide⟩
  | 1 => ⟨5, by decide⟩
  | 2 => ⟨6, by decide⟩
  | 3 => ⟨7, by decide⟩
  | 4 => ⟨0, by decide⟩
  | 5 => ⟨1, by decide⟩
  | 6 => ⟨2, by decide⟩
  | 7 => ⟨3, by decide⟩
  | 8 => ⟨10, by decide⟩
  | 9 => ⟨11, by decide⟩
  | 10 => ⟨8, by decide⟩
  | _ => ⟨9, by decide⟩

/-- Involution permutation on extreme flux rays: (l1<->l2, l3<->l5, l4<->l6). -/
def permRay (q : Fin 6) : Fin 6 :=
  match q.val with
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨4, by decide⟩
  | 3 => ⟨5, by decide⟩
  | 4 => ⟨2, by decide⟩
  | _ => ⟨3, by decide⟩

theorem permSp_invol : ∀ i : Fin 9, permSp (permSp i) = i := by decide
theorem permRx_invol : ∀ j : Fin 12, permRx (permRx j) = j := by decide
theorem permRay_invol : ∀ q : Fin 6, permRay (permRay q) = q := by decide

theorem network_involution_N_equiv :
    ∀ (i : Fin 9) (j : Fin 12), stoichMatN (permSp i) (permRx j) = stoichMatN i j := by
  decide

theorem network_involution_B_equiv :
    ∀ (i : Fin 9) (j : Fin 12), reactMatB (permSp i) (permRx j) = reactMatB i j := by
  decide

theorem network_involution_E_equiv :
    ∀ (j : Fin 12) (q : Fin 6), extremeMatE (permRx j) (permRay q) = extremeMatE j q := by
  decide

universe u

section FieldNetwork

variable {K : Type u} [LinOrderedField K]

/-- Flux vector l = (l1, l2, l3, l4, l5, l6) in K_{>0}^2 x K_{>=0}^4. -/
def ValidFlux (l : Fin 6 → K) : Prop :=
  (𝟎 <ᶠ l ⟨0, by decide⟩) ∧ (𝟎 <ᶠ l ⟨1, by decide⟩) ∧
  (𝟎 ≤ᶠ l ⟨2, by decide⟩) ∧ (𝟎 ≤ᶠ l ⟨3, by decide⟩) ∧
  (𝟎 ≤ᶠ l ⟨4, by decide⟩) ∧ (𝟎 ≤ᶠ l ⟨5, by decide⟩)

/-- Involution action on flux coordinates l. -/
def sigmaL (l : Fin 6 → K) : Fin 6 → K := fun q => l (permRay q)

theorem sigmaL_preserves_valid {l : Fin 6 → K} (hl : ValidFlux l) : ValidFlux (sigmaL l) := by
  rcases hl with ⟨h0, h1, h2, h3, h4, h5⟩
  exact ⟨h1, h0, h4, h5, h2, h3⟩

/-- Reaction flux vector v = E * l. -/
def reactionFlux (l : Fin 6 → K) (j : Fin 12) : K :=
  finSum 6 (fun q => intCastK (extremeMatE j q) *ᶠ l q)

private theorem finSum_perm6 (f : Fin 6 → K) :
    finSum 6 (fun q => f (permRay q)) = finSum 6 f := by
  let a := f ⟨0, by decide⟩
  let b := f ⟨1, by decide⟩
  let c := f ⟨2, by decide⟩
  let d := f ⟨3, by decide⟩
  let e := f ⟨4, by decide⟩
  let g := f ⟨5, by decide⟩
  have hL : finSum 6 (fun q => f (permRay q)) = (((((𝟎 +ᶠ b) +ᶠ a) +ᶠ e) +ᶠ g) +ᶠ c) +ᶠ d := rfl
  have hR : finSum 6 f = (((((𝟎 +ᶠ a) +ᶠ b) +ᶠ c) +ᶠ d) +ᶠ e) +ᶠ g := rfl
  rw [hL, hR, zero_add, zero_add]
  calc ((((b +ᶠ a) +ᶠ e) +ᶠ g) +ᶠ c) +ᶠ d
      = (((a +ᶠ b) +ᶠ e) +ᶠ g) +ᶠ (c +ᶠ d) := by rw [add_comm b a, add_assoc]
    _ = ((a +ᶠ b) +ᶠ (e +ᶠ g)) +ᶠ (c +ᶠ d) := by rw [add_assoc (a +ᶠ b) e g]
    _ = (a +ᶠ b) +ᶠ ((e +ᶠ g) +ᶠ (c +ᶠ d)) := by rw [add_assoc]
    _ = (a +ᶠ b) +ᶠ ((c +ᶠ d) +ᶠ (e +ᶠ g)) := by rw [add_comm (e +ᶠ g) (c +ᶠ d)]
    _ = ((a +ᶠ b) +ᶠ (c +ᶠ d)) +ᶠ (e +ᶠ g) := by rw [← add_assoc]
    _ = ((((a +ᶠ b) +ᶠ c) +ᶠ d) +ᶠ e) +ᶠ g := by rw [← add_assoc (a +ᶠ b) c d, ← add_assoc]

private theorem finSum_perm12 (f : Fin 12 → K) :
    finSum 12 (fun j => f (permRx j)) = finSum 12 f := by
  let x0 := f ⟨0, by decide⟩
  let x1 := f ⟨1, by decide⟩
  let x2 := f ⟨2, by decide⟩
  let x3 := f ⟨3, by decide⟩
  let x4 := f ⟨4, by decide⟩
  let x5 := f ⟨5, by decide⟩
  let x6 := f ⟨6, by decide⟩
  let x7 := f ⟨7, by decide⟩
  let x8 := f ⟨8, by decide⟩
  let x9 := f ⟨9, by decide⟩
  let x10 := f ⟨10, by decide⟩
  let x11 := f ⟨11, by decide⟩
  let A := ((x0 +ᶠ x1) +ᶠ x2) +ᶠ x3
  let B := ((x4 +ᶠ x5) +ᶠ x6) +ᶠ x7
  let C := x8 +ᶠ x9
  let D := x10 +ᶠ x11
  have hL0 : finSum 12 (fun j => f (permRx j)) =
      (((((((((((𝟎 +ᶠ x4) +ᶠ x5) +ᶠ x6) +ᶠ x7) +ᶠ x0) +ᶠ x1) +ᶠ x2) +ᶠ x3) +ᶠ x10) +ᶠ x11) +ᶠ x8) +ᶠ x9 := rfl
  have hR0 : finSum 12 f =
      (((((((((((𝟎 +ᶠ x0) +ᶠ x1) +ᶠ x2) +ᶠ x3) +ᶠ x4) +ᶠ x5) +ᶠ x6) +ᶠ x7) +ᶠ x8) +ᶠ x9) +ᶠ x10) +ᶠ x11 := rfl
  rw [hL0, hR0, zero_add, zero_add]
  have hLHS : x4 +ᶠ x5 +ᶠ x6 +ᶠ x7 +ᶠ x0 +ᶠ x1 +ᶠ x2 +ᶠ x3 +ᶠ x10 +ᶠ x11 +ᶠ x8 +ᶠ x9 =
      (B +ᶠ A) +ᶠ (D +ᶠ C) := by
    calc x4 +ᶠ x5 +ᶠ x6 +ᶠ x7 +ᶠ x0 +ᶠ x1 +ᶠ x2 +ᶠ x3 +ᶠ x10 +ᶠ x11 +ᶠ x8 +ᶠ x9
        = B +ᶠ x0 +ᶠ x1 +ᶠ x2 +ᶠ x3 +ᶠ x10 +ᶠ x11 +ᶠ C := by rw [add_assoc]
      _ = B +ᶠ x0 +ᶠ x1 +ᶠ x2 +ᶠ x3 +ᶠ (D +ᶠ C) := by
            rw [add_assoc (B +ᶠ x0 +ᶠ x1 +ᶠ x2 +ᶠ x3) x10 x11, add_assoc _ D C]
      _ = (B +ᶠ A) +ᶠ (D +ᶠ C) := by
            congr 1
            rw [add_assoc B x0 x1, add_assoc B (x0 +ᶠ x1) x2, add_assoc B (x0 +ᶠ x1 +ᶠ x2) x3]
  have hRHS : x0 +ᶠ x1 +ᶠ x2 +ᶠ x3 +ᶠ x4 +ᶠ x5 +ᶠ x6 +ᶠ x7 +ᶠ x8 +ᶠ x9 +ᶠ x10 +ᶠ x11 =
      (A +ᶠ B) +ᶠ (C +ᶠ D) := by
    calc x0 +ᶠ x1 +ᶠ x2 +ᶠ x3 +ᶠ x4 +ᶠ x5 +ᶠ x6 +ᶠ x7 +ᶠ x8 +ᶠ x9 +ᶠ x10 +ᶠ x11
        = A +ᶠ x4 +ᶠ x5 +ᶠ x6 +ᶠ x7 +ᶠ x8 +ᶠ x9 +ᶠ D := by rw [add_assoc]
      _ = A +ᶠ x4 +ᶠ x5 +ᶠ x6 +ᶠ x7 +ᶠ (C +ᶠ D) := by
            rw [add_assoc (A +ᶠ x4 +ᶠ x5 +ᶠ x6 +ᶠ x7) x8 x9, add_assoc _ C D]
      _ = (A +ᶠ B) +ᶠ (C +ᶠ D) := by
            congr 1
            rw [add_assoc A x4 x5, add_assoc A (x4 +ᶠ x5) x6, add_assoc A (x4 +ᶠ x5 +ᶠ x6) x7]
  rw [hLHS, hRHS, add_comm B A, add_comm D C]

/-- Reaction fluxes transform equivariantly under sigmaL:
    v(sigmaL l)_{permRx j} = v(l)_j. -/
theorem reactionFlux_involution_equiv (l : Fin 6 → K) (j : Fin 12) :
    reactionFlux (sigmaL l) (permRx j) = reactionFlux l j := by
  unfold reactionFlux sigmaL
  rw [← finSum_perm6 (fun q => intCastK (extremeMatE (permRx j) q) *ᶠ l (permRay q))]
  apply finSum_congr
  intro q
  rw [permRay_invol, network_involution_E_equiv]

/-- Mass-action convex-parameter Jacobian matrix entry:
    J(h, l)_{i, k} = sum_j N_{i,j} * v_j(l) * B_{k,j} * h_k. -/
def speciesCoord (h : SpeciesVec K) (i : Fin 9) : K :=
  match i.val with
  | 0 => h.S0
  | 1 => h.S1
  | 2 => h.S2
  | 3 => h.Ke
  | 4 => h.Fe
  | 5 => h.KS0
  | 6 => h.KS1
  | 7 => h.FS2
  | _ => h.FS1

omit [LinOrderedField K] in
theorem speciesCoord_sigmaH (h : SpeciesVec K) (i : Fin 9) :
    speciesCoord (sigmaH h) (permSp i) = speciesCoord h i := by
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl
  | ⟨6, _⟩ => rfl
  | ⟨7, _⟩ => rfl
  | ⟨8, _⟩ => rfl

def jacobianEntry (h : SpeciesVec K) (l : Fin 6 → K) (i k : Fin 9) : K :=
  finSum 12 (fun j =>
    intCastK (stoichMatN i j) *ᶠ reactionFlux l j *ᶠ intCastK (reactMatB k j) *ᶠ speciesCoord h k)

/-- Theorem (Exact Jacobian Permutation Conjugacy under the Network Involution sigma):
    J(sigmaH h, sigmaL l)_{permSp i, permSp k} = J(h, l)_{i, k}
    identically for all species i, k in Fin 9 over any linearly ordered field K.
    Equivalently, J(sigma(h), sigma(l)) = P_sigma * J(h, l) * P_sigma^{-1}, so
    sigma preserves the characteristic polynomial and every Hurwitz determinant identically. -/
theorem jacobian_involution_conjugacy (h : SpeciesVec K) (l : Fin 6 → K) (i k : Fin 9) :
    jacobianEntry (sigmaH h) (sigmaL l) (permSp i) (permSp k) = jacobianEntry h l i k := by
  unfold jacobianEntry
  rw [← finSum_perm12 (fun j =>
    intCastK (stoichMatN (permSp i) j) *ᶠ reactionFlux (sigmaL l) j *ᶠ
      intCastK (reactMatB (permSp k) j) *ᶠ speciesCoord (sigmaH h) (permSp k))]
  apply finSum_congr
  intro j
  rw [network_involution_N_equiv, reactionFlux_involution_equiv,
      network_involution_B_equiv, speciesCoord_sigmaH]

/-- Exact flux factor of a6(h, l) = a6FluxFactor(l) * a6Tilde(h):
    F(l) = l1 * l2 * (l1 + l3) * (l2 + l4) * (l2 + l5) * (l1 + l6). -/
def a6FluxFactor (l : Fin 6 → K) : K :=
  let l1 := l ⟨0, by decide⟩
  let l2 := l ⟨1, by decide⟩
  let l3 := l ⟨2, by decide⟩
  let l4 := l ⟨3, by decide⟩
  let l5 := l ⟨4, by decide⟩
  let l6 := l ⟨5, by decide⟩
  l1 *ᶠ l2 *ᶠ (l1 +ᶠ l3) *ᶠ (l2 +ᶠ l4) *ᶠ (l2 +ᶠ l5) *ᶠ (l1 +ᶠ l6)

/-- Theorem: The flux factor F(l) is strictly positive across ALL 16 reversibility
    subnetworks (every l in K_{>0}^2 x K_{>=0}^4). -/
theorem a6_flux_factor_pos {l : Fin 6 → K} (hl : ValidFlux l) :
    𝟎 <ᶠ a6FluxFactor l := by
  rcases hl with ⟨h0, h1, h2, h3, h4, h5⟩
  unfold a6FluxFactor
  have p13 : 𝟎 <ᶠ l ⟨0, by decide⟩ +ᶠ l ⟨2, by decide⟩ := by
    have t := add_lt_add_of_lt_of_le h0 h2; rw [zero_add] at t; exact t
  have p24 : 𝟎 <ᶠ l ⟨1, by decide⟩ +ᶠ l ⟨3, by decide⟩ := by
    have t := add_lt_add_of_lt_of_le h1 h3; rw [zero_add] at t; exact t
  have p25 : 𝟎 <ᶠ l ⟨1, by decide⟩ +ᶠ l ⟨4, by decide⟩ := by
    have t := add_lt_add_of_lt_of_le h1 h4; rw [zero_add] at t; exact t
  have p16 : 𝟎 <ᶠ l ⟨0, by decide⟩ +ᶠ l ⟨5, by decide⟩ := by
    have t := add_lt_add_of_lt_of_le h0 h5; rw [zero_add] at t; exact t
  exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos h0 h1) p13) p24) p25) p16

/-- Theorem: The flux factor F(l) is identically invariant under sigmaL. -/
theorem a6_flux_factor_involution (l : Fin 6 → K) :
    a6FluxFactor (sigmaL l) = a6FluxFactor l := by
  unfold a6FluxFactor sigmaL permRay
  simp only
  let l1 := l ⟨0, by decide⟩
  let l2 := l ⟨1, by decide⟩
  let l3 := l ⟨2, by decide⟩
  let l4 := l ⟨3, by decide⟩
  let l5 := l ⟨4, by decide⟩
  let l6 := l ⟨5, by decide⟩
  let A := l1 +ᶠ l3
  let B := l2 +ᶠ l4
  let C := l2 +ᶠ l5
  let D := l1 +ᶠ l6
  calc l2 *ᶠ l1 *ᶠ C *ᶠ D *ᶠ A *ᶠ B
      = (l1 *ᶠ l2) *ᶠ ((C *ᶠ D) *ᶠ (A *ᶠ B)) := by
          rw [mul_comm l2 l1, mul_assoc (l1 *ᶠ l2) C D, mul_assoc (l1 *ᶠ l2) (C *ᶠ D) A,
              mul_assoc (l1 *ᶠ l2) ((C *ᶠ D) *ᶠ A) B, mul_assoc (C *ᶠ D) A B]
    _ = (l1 *ᶠ l2) *ᶠ ((A *ᶠ B) *ᶠ (C *ᶠ D)) := by rw [mul_comm (C *ᶠ D) (A *ᶠ B)]
    _ = l1 *ᶠ l2 *ᶠ A *ᶠ B *ᶠ C *ᶠ D := by
          rw [← mul_assoc (A *ᶠ B) C D, ← mul_assoc (l1 *ᶠ l2) ((A *ᶠ B) *ᶠ C) D,
              ← mul_assoc (l1 *ᶠ l2) (A *ᶠ B) C, ← mul_assoc (l1 *ᶠ l2) A B]

/-- Exact 25-monomial concentration factor a6_tilde(h) of Theorem 1, grouped into
    7 boundary-nonneg differences (14 monomials) plus 11 strictly positive monomials
    (= 18 positive + 7 negative = 25 monomials total). -/
def a6Tilde (h : SpeciesVec K) : K :=
  let s0 := h.S0; let s1 := h.S1; let s2 := h.S2
  let k := h.Ke; let f := h.Fe
  let ks0 := h.KS0; let ks1 := h.KS1; let fs2 := h.FS2; let fs1 := h.FS1
  (s1 *ᶠ s2 *ᶠ ks0 *ᶠ ks1 *ᶠ fs1 *ᶠ (fs2 -ᶠ f) +ᶠ
   s0 *ᶠ s1 *ᶠ ks1 *ᶠ fs2 *ᶠ fs1 *ᶠ (ks0 -ᶠ k)) +ᶠ
  (s0 *ᶠ s1 *ᶠ s2 *ᶠ ks1 *ᶠ fs1 *ᶠ (fs2 -ᶠ f) +ᶠ
   s0 *ᶠ s1 *ᶠ s2 *ᶠ ks1 *ᶠ fs1 *ᶠ (ks0 -ᶠ k)) +ᶠ
  (s1 *ᶠ s2 *ᶠ k *ᶠ ks1 *ᶠ fs1 *ᶠ (fs2 -ᶠ f) +ᶠ
   s0 *ᶠ s1 *ᶠ f *ᶠ ks1 *ᶠ fs1 *ᶠ (ks0 -ᶠ k)) +ᶠ
  (s0 *ᶠ s2 *ᶠ ks1 *ᶠ fs1 *ᶠ (ks0 *ᶠ fs2 -ᶠ k *ᶠ f)) +ᶠ
  ((natCastK 2 *ᶠ (s1 *ᶠ s2 *ᶠ k *ᶠ ks0 *ᶠ fs2 *ᶠ fs1) +ᶠ
    natCastK 2 *ᶠ (s0 *ᶠ s1 *ᶠ f *ᶠ ks0 *ᶠ ks1 *ᶠ fs2)) +ᶠ
   (s1 *ᶠ s2 *ᶠ k *ᶠ f *ᶠ ks0 *ᶠ fs2 +ᶠ
    s0 *ᶠ s1 *ᶠ k *ᶠ f *ᶠ ks0 *ᶠ fs2) +ᶠ
   (s0 *ᶠ s2 *ᶠ k *ᶠ ks0 *ᶠ fs2 *ᶠ fs1 +ᶠ
    s0 *ᶠ s2 *ᶠ f *ᶠ ks0 *ᶠ ks1 *ᶠ fs2) +ᶠ
   (s0 *ᶠ s2 *ᶠ k *ᶠ f *ᶠ ks0 *ᶠ fs2) +ᶠ
   (s0 *ᶠ s1 *ᶠ s2 *ᶠ ks0 *ᶠ fs2 *ᶠ fs1 +ᶠ
    s0 *ᶠ s1 *ᶠ s2 *ᶠ ks0 *ᶠ ks1 *ᶠ fs2) +ᶠ
   (s0 *ᶠ s1 *ᶠ s2 *ᶠ k *ᶠ ks0 *ᶠ fs2 +ᶠ
    s0 *ᶠ s1 *ᶠ s2 *ᶠ f *ᶠ ks0 *ᶠ fs2))

/-- Theorem: On Cone 1a (KS0 >= K, FS2 >= F), a6Tilde(h) is STRICTLY POSITIVE
    everywhere (including on the closed boundary KS0 = K, FS2 = F). -/
theorem a6_tilde_cone1a_pos {h : SpeciesVec K} (hp : PosSpecies h) (hc : InCone1a h) :
    𝟎 <ᶠ a6Tilde h := by
  rcases hp with ⟨hs0, hs1, hs2, hk, hf, hks0, hks1, hfs2, hfs1⟩
  rcases hc with ⟨hK, hF⟩
  have hdK : 𝟎 ≤ᶠ h.KS0 -ᶠ h.Ke := by
    have t := add_le_add_right hK (negF h.Ke); rw [add_right_neg] at t; exact t
  have hdF : 𝟎 ≤ᶠ h.FS2 -ᶠ h.Fe := by
    have t := add_le_add_right hF (negF h.Fe); rw [add_right_neg] at t; exact t
  have hdKF : 𝟎 ≤ᶠ h.KS0 *ᶠ h.FS2 -ᶠ h.Ke *ᶠ h.Fe := by
    have hmul : h.Ke *ᶠ h.Fe ≤ᶠ h.KS0 *ᶠ h.FS2 :=
      le_trans (mul_le_mul_of_nonneg_right hK (le_of_lt hf))
               (mul_le_mul_of_nonneg_left hF (le_of_lt hks0))
    have t := add_le_add_right hmul (negF (h.Ke *ᶠ h.Fe)); rw [add_right_neg] at t; exact t
  have pnn := fun {x : K} (hx : 𝟎 <ᶠ x) => le_of_lt hx
  have mnn := fun {x y : K} (hx : 𝟎 ≤ᶠ x) (hy : 𝟎 ≤ᶠ y) => mul_nonneg hx hy
  have ann := fun {x y : K} (hx : 𝟎 ≤ᶠ x) (hy : 𝟎 ≤ᶠ y) => by
    have t := add_le_add hx hy; rw [zero_add] at t; exact t
  have apos := fun {x y : K} (hx : 𝟎 <ᶠ x) (hy : 𝟎 <ᶠ y) => by
    have t := add_lt_add_of_lt_of_le hx (le_of_lt hy); rw [zero_add] at t; exact t
  have h2pos : (𝟎 : K) <ᶠ natCastK 2 := natCastK_pos (by decide)
  unfold a6Tilde
  have gA1 : 𝟎 ≤ᶠ h.S1 *ᶠ h.S2 *ᶠ h.KS0 *ᶠ h.KS1 *ᶠ h.FS1 *ᶠ (h.FS2 -ᶠ h.Fe) :=
    mnn (mnn (mnn (mnn (mnn (pnn hs1) (pnn hs2)) (pnn hks0)) (pnn hks1)) (pnn hfs1)) hdF
  have gA2 : 𝟎 ≤ᶠ h.S0 *ᶠ h.S1 *ᶠ h.KS1 *ᶠ h.FS2 *ᶠ h.FS1 *ᶠ (h.KS0 -ᶠ h.Ke) :=
    mnn (mnn (mnn (mnn (mnn (pnn hs0) (pnn hs1)) (pnn hks1)) (pnn hfs2)) (pnn hfs1)) hdK
  have gA3 : 𝟎 ≤ᶠ h.S0 *ᶠ h.S1 *ᶠ h.S2 *ᶠ h.KS1 *ᶠ h.FS1 *ᶠ (h.FS2 -ᶠ h.Fe) :=
    mnn (mnn (mnn (mnn (mnn (pnn hs0) (pnn hs1)) (pnn hs2)) (pnn hks1)) (pnn hfs1)) hdF
  have gA4 : 𝟎 ≤ᶠ h.S0 *ᶠ h.S1 *ᶠ h.S2 *ᶠ h.KS1 *ᶠ h.FS1 *ᶠ (h.KS0 -ᶠ h.Ke) :=
    mnn (mnn (mnn (mnn (mnn (pnn hs0) (pnn hs1)) (pnn hs2)) (pnn hks1)) (pnn hfs1)) hdK
  have gB1 : 𝟎 ≤ᶠ h.S1 *ᶠ h.S2 *ᶠ h.Ke *ᶠ h.KS1 *ᶠ h.FS1 *ᶠ (h.FS2 -ᶠ h.Fe) :=
    mnn (mnn (mnn (mnn (mnn (pnn hs1) (pnn hs2)) (pnn hk)) (pnn hks1)) (pnn hfs1)) hdF
  have gB2 : 𝟎 ≤ᶠ h.S0 *ᶠ h.S1 *ᶠ h.Fe *ᶠ h.KS1 *ᶠ h.FS1 *ᶠ (h.KS0 -ᶠ h.Ke) :=
    mnn (mnn (mnn (mnn (mnn (pnn hs0) (pnn hs1)) (pnn hf)) (pnn hks1)) (pnn hfs1)) hdK
  have gB3 : 𝟎 ≤ᶠ h.S0 *ᶠ h.S2 *ᶠ h.KS1 *ᶠ h.FS1 *ᶠ (h.KS0 *ᶠ h.FS2 -ᶠ h.Ke *ᶠ h.Fe) :=
    mnn (mnn (mnn (mnn (pnn hs0) (pnn hs2)) (pnn hks1)) (pnn hfs1)) hdKF
  have gAB : 𝟎 ≤ᶠ (h.S1 *ᶠ h.S2 *ᶠ h.KS0 *ᶠ h.KS1 *ᶠ h.FS1 *ᶠ (h.FS2 -ᶠ h.Fe) +ᶠ
      h.S0 *ᶠ h.S1 *ᶠ h.KS1 *ᶠ h.FS2 *ᶠ h.FS1 *ᶠ (h.KS0 -ᶠ h.Ke)) +ᶠ
     (h.S0 *ᶠ h.S1 *ᶠ h.S2 *ᶠ h.KS1 *ᶠ h.FS1 *ᶠ (h.FS2 -ᶠ h.Fe) +ᶠ
      h.S0 *ᶠ h.S1 *ᶠ h.S2 *ᶠ h.KS1 *ᶠ h.FS1 *ᶠ (h.KS0 -ᶠ h.Ke)) +ᶠ
     (h.S1 *ᶠ h.S2 *ᶠ h.Ke *ᶠ h.KS1 *ᶠ h.FS1 *ᶠ (h.FS2 -ᶠ h.Fe) +ᶠ
      h.S0 *ᶠ h.S1 *ᶠ h.Fe *ᶠ h.KS1 *ᶠ h.FS1 *ᶠ (h.KS0 -ᶠ h.Ke)) +ᶠ
     (h.S0 *ᶠ h.S2 *ᶠ h.KS1 *ᶠ h.FS1 *ᶠ (h.KS0 *ᶠ h.FS2 -ᶠ h.Ke *ᶠ h.Fe)) :=
    ann (ann (ann (ann gA1 gA2) (ann gA3 gA4)) (ann gB1 gB2)) gB3
  have c1 : 𝟎 <ᶠ natCastK 2 *ᶠ (h.S1 *ᶠ h.S2 *ᶠ h.Ke *ᶠ h.KS0 *ᶠ h.FS2 *ᶠ h.FS1) :=
    mul_pos h2pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hs1 hs2) hk) hks0) hfs2) hfs1)
  have c2 : 𝟎 <ᶠ natCastK 2 *ᶠ (h.S0 *ᶠ h.S1 *ᶠ h.Fe *ᶠ h.KS0 *ᶠ h.KS1 *ᶠ h.FS2) :=
    mul_pos h2pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs1) hf) hks0) hks1) hfs2)
  have c3 : 𝟎 <ᶠ h.S1 *ᶠ h.S2 *ᶠ h.Ke *ᶠ h.Fe *ᶠ h.KS0 *ᶠ h.FS2 :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hs1 hs2) hk) hf) hks0) hfs2
  have c4 : 𝟎 <ᶠ h.S0 *ᶠ h.S1 *ᶠ h.Ke *ᶠ h.Fe *ᶠ h.KS0 *ᶠ h.FS2 :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs1) hk) hf) hks0) hfs2
  have c5 : 𝟎 <ᶠ h.S0 *ᶠ h.S2 *ᶠ h.Ke *ᶠ h.KS0 *ᶠ h.FS2 *ᶠ h.FS1 :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs2) hk) hks0) hfs2) hfs1
  have c6 : 𝟎 <ᶠ h.S0 *ᶠ h.S2 *ᶠ h.Fe *ᶠ h.KS0 *ᶠ h.KS1 *ᶠ h.FS2 :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs2) hf) hks0) hks1) hfs2
  have c7 : 𝟎 <ᶠ h.S0 *ᶠ h.S2 *ᶠ h.Ke *ᶠ h.Fe *ᶠ h.KS0 *ᶠ h.FS2 :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs2) hk) hf) hks0) hfs2
  have c8 : 𝟎 <ᶠ h.S0 *ᶠ h.S1 *ᶠ h.S2 *ᶠ h.KS0 *ᶠ h.FS2 *ᶠ h.FS1 :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs1) hs2) hks0) hfs2) hfs1
  have c9 : 𝟎 <ᶠ h.S0 *ᶠ h.S1 *ᶠ h.S2 *ᶠ h.KS0 *ᶠ h.KS1 *ᶠ h.FS2 :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs1) hs2) hks0) hks1) hfs2
  have c10 : 𝟎 <ᶠ h.S0 *ᶠ h.S1 *ᶠ h.S2 *ᶠ h.Ke *ᶠ h.KS0 *ᶠ h.FS2 :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs1) hs2) hk) hks0) hfs2
  have c11 : 𝟎 <ᶠ h.S0 *ᶠ h.S1 *ᶠ h.S2 *ᶠ h.Fe *ᶠ h.KS0 *ᶠ h.FS2 :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs1) hs2) hf) hks0) hfs2
  have gC : 𝟎 <ᶠ ((natCastK 2 *ᶠ (h.S1 *ᶠ h.S2 *ᶠ h.Ke *ᶠ h.KS0 *ᶠ h.FS2 *ᶠ h.FS1) +ᶠ
      natCastK 2 *ᶠ (h.S0 *ᶠ h.S1 *ᶠ h.Fe *ᶠ h.KS0 *ᶠ h.KS1 *ᶠ h.FS2)) +ᶠ
     (h.S1 *ᶠ h.S2 *ᶠ h.Ke *ᶠ h.Fe *ᶠ h.KS0 *ᶠ h.FS2 +ᶠ
      h.S0 *ᶠ h.S1 *ᶠ h.Ke *ᶠ h.Fe *ᶠ h.KS0 *ᶠ h.FS2) +ᶠ
     (h.S0 *ᶠ h.S2 *ᶠ h.Ke *ᶠ h.KS0 *ᶠ h.FS2 *ᶠ h.FS1 +ᶠ
      h.S0 *ᶠ h.S2 *ᶠ h.Fe *ᶠ h.KS0 *ᶠ h.KS1 *ᶠ h.FS2) +ᶠ
     (h.S0 *ᶠ h.S2 *ᶠ h.Ke *ᶠ h.Fe *ᶠ h.KS0 *ᶠ h.FS2) +ᶠ
     (h.S0 *ᶠ h.S1 *ᶠ h.S2 *ᶠ h.KS0 *ᶠ h.FS2 *ᶠ h.FS1 +ᶠ
      h.S0 *ᶠ h.S1 *ᶠ h.S2 *ᶠ h.KS0 *ᶠ h.KS1 *ᶠ h.FS2) +ᶠ
     (h.S0 *ᶠ h.S1 *ᶠ h.S2 *ᶠ h.Ke *ᶠ h.KS0 *ᶠ h.FS2 +ᶠ
      h.S0 *ᶠ h.S1 *ᶠ h.S2 *ᶠ h.Fe *ᶠ h.KS0 *ᶠ h.FS2)) :=
    apos (apos (apos (apos (apos (apos c1 c2) (apos c3 c4)) (apos c5 c6)) c7) (apos c8 c9)) (apos c10 c11)
  have hfin := add_lt_add_of_le_of_lt gAB gC
  rw [zero_add] at hfin
  exact hfin

/-- Conditional Bridge Theorem (Theorem 4 Bridge):
    This theorem is a conditional algebraic bridge parameterized by arbitrary coefficient
    functions a1..a6 : SpeciesVec K -> (Fin 6 -> K) -> K. Under the explicit hypotheses:
      (1) hSym: sigma-invariance of a1..a6 under (sigmaH, sigmaL),
      (2) hA6Fac: exact a6 factorization a6(h, l) = a6FluxFactor(l) * a6Tilde(h),
      (3) hH3Pos, hH4Pos: global positivity H3 > 0 and H4 > 0 on K_{>0}^9 x (K_{>0}^2 x K_{>=0}^4),
      (4) hCone1a..hCone3: cone-wise positivity a6Tilde(h) >= 0 -> H5(h, l) > 0 on the
          four canonical cones (Cone 1a, Cone 1b, Cone 2, Cone 3),
    no point (h, l) in K_{>0}^9 x (K_{>0}^2 x K_{>=0}^4) admits any purely imaginary root
    pair +-i*omega (omega != 0) of z^6 + a1*z^5 + ... + a6.
    Scope note: Lean mechanizes the Jacobian involution conjugacy
    J(sigma(h), sigma(l)) = P_sigma J(h, l) P_sigma^{-1} above, while linking a1..a6 to
    the 9x9 Jacobian characteristic polynomial and certifying hypotheses (1)-(4) across
    all polynomial expansions are performed by the Layer 2 exact verifiers. -/
theorem theorem4_global_no_pure_imag_eigenvalues
    (a1 a2 a3 a4 a5 a6 : SpeciesVec K → (Fin 6 → K) → K)
    (hSym : ∀ h l,
      a1 (sigmaH h) (sigmaL l) = a1 h l ∧
      a2 (sigmaH h) (sigmaL l) = a2 h l ∧
      a3 (sigmaH h) (sigmaL l) = a3 h l ∧
      a4 (sigmaH h) (sigmaL l) = a4 h l ∧
      a5 (sigmaH h) (sigmaL l) = a5 h l ∧
      a6 (sigmaH h) (sigmaL l) = a6 h l)
    (hA6Fac : ∀ h l, a6 h l = a6FluxFactor l *ᶠ a6Tilde h)
    (hH3Pos : ∀ h l, PosSpecies h → ValidFlux l →
      𝟎 <ᶠ hurwitzH3 (a1 h l) (a2 h l) (a3 h l) (a4 h l) (a5 h l))
    (hH4Pos : ∀ h l, PosSpecies h → ValidFlux l →
      𝟎 <ᶠ hurwitzH4 (a1 h l) (a2 h l) (a3 h l) (a4 h l) (a5 h l) (a6 h l))
    (hCone1a : ∀ h l, PosSpecies h → ValidFlux l → InCone1a h → 𝟎 ≤ᶠ a6Tilde h →
      𝟎 <ᶠ hurwitzH5 (a1 h l) (a2 h l) (a3 h l) (a4 h l) (a5 h l) (a6 h l))
    (hCone1b : ∀ h l, PosSpecies h → ValidFlux l → InCone1b h → 𝟎 ≤ᶠ a6Tilde h →
      𝟎 <ᶠ hurwitzH5 (a1 h l) (a2 h l) (a3 h l) (a4 h l) (a5 h l) (a6 h l))
    (hCone2  : ∀ h l, PosSpecies h → ValidFlux l → InCone2 h → 𝟎 ≤ᶠ a6Tilde h →
      𝟎 <ᶠ hurwitzH5 (a1 h l) (a2 h l) (a3 h l) (a4 h l) (a5 h l) (a6 h l))
    (hCone3  : ∀ h l, PosSpecies h → ValidFlux l → InCone3 h → 𝟎 ≤ᶠ a6Tilde h →
      𝟎 <ᶠ hurwitzH5 (a1 h l) (a2 h l) (a3 h l) (a4 h l) (a5 h l) (a6 h l)) :
    ∀ h l, PosSpecies h → ValidFlux l →
      ¬ HasPureImagRoot (a1 h l) (a2 h l) (a3 h l) (a4 h l) (a5 h l) (a6 h l) := by
  intro h l hp hl
  have hGlobal : ∀ h', PosSpecies h' → ∀ l', ValidFlux l' →
      ¬ HasPureImagRoot (a1 h' l') (a2 h' l') (a3 h' l') (a4 h' l') (a5 h' l') (a6 h' l') := by
    apply cone_symmetry_reduction
      (P := fun h' => ∀ l', ValidFlux l' →
        ¬ HasPureImagRoot (a1 h' l') (a2 h' l') (a3 h' l') (a4 h' l') (a5 h' l') (a6 h' l'))
    · intro h' _ hP l' hl'
      have hPl := hP (sigmaL l') (sigmaL_preserves_valid hl')
      rcases hSym h' l' with ⟨e1, e2, e3, e4, e5, e6⟩
      rw [e1, e2, e3, e4, e5, e6] at hPl
      exact hPl
    · intro h' hp' hc l' hl'
      apply no_pure_imag_root_of_hurwitz (hH3Pos h' l' hp' hl') (hH4Pos h' l' hp' hl')
      intro ha6
      rw [hA6Fac] at ha6
      have ht : 𝟎 <ᶠ a6Tilde h' :=
        pos_of_mul_pos_right (a6_flux_factor_pos hl') (by rw [mul_comm]; exact ha6)
      exact ne_of_gt (hCone1a h' l' hp' hl' hc (le_of_lt ht))
    · intro h' hp' hc l' hl'
      apply no_pure_imag_root_of_hurwitz (hH3Pos h' l' hp' hl') (hH4Pos h' l' hp' hl')
      intro ha6
      rw [hA6Fac] at ha6
      have ht : 𝟎 <ᶠ a6Tilde h' :=
        pos_of_mul_pos_right (a6_flux_factor_pos hl') (by rw [mul_comm]; exact ha6)
      exact ne_of_gt (hCone1b h' l' hp' hl' hc (le_of_lt ht))
    · intro h' hp' hc l' hl'
      apply no_pure_imag_root_of_hurwitz (hH3Pos h' l' hp' hl') (hH4Pos h' l' hp' hl')
      intro ha6
      rw [hA6Fac] at ha6
      have ht : 𝟎 <ᶠ a6Tilde h' :=
        pos_of_mul_pos_right (a6_flux_factor_pos hl') (by rw [mul_comm]; exact ha6)
      exact ne_of_gt (hCone2 h' l' hp' hl' hc (le_of_lt ht))
    · intro h' hp' hc l' hl'
      apply no_pure_imag_root_of_hurwitz (hH3Pos h' l' hp' hl') (hH4Pos h' l' hp' hl')
      intro ha6
      rw [hA6Fac] at ha6
      have ht : 𝟎 <ᶠ a6Tilde h' :=
        pos_of_mul_pos_right (a6_flux_factor_pos hl') (by rw [mul_comm]; exact ha6)
      exact ne_of_gt (hCone3 h' l' hp' hl' hc (le_of_lt ht))
  exact hGlobal h hp l hl

end FieldNetwork

end MapkHopfCert
