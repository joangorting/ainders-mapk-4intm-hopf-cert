/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.

Exact 4-cone covering of the positive concentration orthant K_{>0}^9 modulo
the network involution sigma, together with shifted linear cone coordinates
preserving boundary positivity.
-/
import MapkHopfCert.OrderedField

namespace MapkHopfCert

universe u

/-- Nine inverse steady-state species concentrations (h_0..h_8) corresponding to
    (S0, S1, S2, K, F, KS0, KS1, FS2, FS1). -/
structure SpeciesVec (K : Type u) where
  S0  : K
  S1  : K
  S2  : K
  Ke  : K
  Fe  : K
  KS0 : K
  KS1 : K
  FS2 : K
  FS1 : K

/-- The canonical kinase-phosphatase involution on species coordinates:
    (S0, S1, S2, K, F, KS0, KS1, FS2, FS1) <-> (S2, S1, S0, F, K, FS2, FS1, KS0, KS1). -/
def sigmaH {K : Type u} (h : SpeciesVec K) : SpeciesVec K :=
  ⟨h.S2, h.S1, h.S0, h.Fe, h.Ke, h.FS2, h.FS1, h.KS0, h.KS1⟩

theorem sigmaH_involutive {K : Type u} (h : SpeciesVec K) : sigmaH (sigmaH h) = h := by
  cases h
  rfl

section ConeCover

variable {K : Type u} [LinOrderedField K]

/-- Strict positivity of all nine species concentrations. -/
def PosSpecies (h : SpeciesVec K) : Prop :=
  (𝟎 <ᶠ h.S0) ∧ (𝟎 <ᶠ h.S1) ∧ (𝟎 <ᶠ h.S2) ∧
  (𝟎 <ᶠ h.Ke) ∧ (𝟎 <ᶠ h.Fe) ∧ (𝟎 <ᶠ h.KS0) ∧
  (𝟎 <ᶠ h.KS1) ∧ (𝟎 <ᶠ h.FS2) ∧ (𝟎 <ᶠ h.FS1)

theorem sigmaH_preserves_pos {h : SpeciesVec K} (hp : PosSpecies h) :
    PosSpecies (sigmaH h) := by
  rcases hp with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨h2, h1, h0, h4, h3, h7, h8, h5, h6⟩

/-- Cone 1a: KS0 >= K and FS2 >= F. -/
def InCone1a (h : SpeciesVec K) : Prop :=
  h.Ke ≤ᶠ h.KS0 ∧ h.Fe ≤ᶠ h.FS2

/-- Cone 1b: K > KS0, FS2 >= F, and S2 >= S0. -/
def InCone1b (h : SpeciesVec K) : Prop :=
  h.KS0 <ᶠ h.Ke ∧ h.Fe ≤ᶠ h.FS2 ∧ h.S0 ≤ᶠ h.S2

/-- Cone 2: K > KS0, FS2 >= F, and S0 > S2. -/
def InCone2 (h : SpeciesVec K) : Prop :=
  h.KS0 <ᶠ h.Ke ∧ h.Fe ≤ᶠ h.FS2 ∧ h.S2 <ᶠ h.S0

/-- Cone 3: K > KS0 and F > FS2. -/
def InCone3 (h : SpeciesVec K) : Prop :=
  h.KS0 <ᶠ h.Ke ∧ h.FS2 <ᶠ h.Fe

private theorem le_or_gt_field (a b : K) : a ≤ᶠ b ∨ b <ᶠ a := by
  rcases le_total a b with h | h
  · exact Or.inl h
  · rcases lt_or_eq_of_le h with hlt | heq
    · exact Or.inr hlt
    · exact Or.inl (heq ▸ le_refl b)

/-- Theorem (Exact 4-Cone Covering Modulo Involution):
    Every point h in K_{>0}^9 lies in Cone 1a, Cone 1b, sigma(Cone 1b),
    Cone 2, sigma(Cone 2), or Cone 3. -/
theorem four_cones_cover_pos_orthant (h : SpeciesVec K) :
    InCone1a h ∨ InCone1b h ∨ InCone1b (sigmaH h) ∨
    InCone2 h ∨ InCone2 (sigmaH h) ∨ InCone3 h := by
  rcases le_or_gt_field h.Ke h.KS0 with hK | hK
  · rcases le_or_gt_field h.Fe h.FS2 with hF | hF
    · exact Or.inl ⟨hK, hF⟩
    · rcases le_or_gt_field h.S2 h.S0 with hS | hS
      · exact Or.inr (Or.inr (Or.inl ⟨hF, hK, hS⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hF, hK, hS⟩))))
  · rcases le_or_gt_field h.Fe h.FS2 with hF | hF
    · rcases le_or_gt_field h.S0 h.S2 with hS | hS
      · exact Or.inr (Or.inl ⟨hK, hF, hS⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hK, hF, hS⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hK, hF⟩))))

/-- Symmetry reduction principle: any sigmaH-invariant property established on the
    four canonical cones holds globally on the entire positive orthant K_{>0}^9. -/
theorem cone_symmetry_reduction (P : SpeciesVec K → Prop)
    (hSym : ∀ h, PosSpecies h → P (sigmaH h) → P h)
    (h1a : ∀ h, PosSpecies h → InCone1a h → P h)
    (h1b : ∀ h, PosSpecies h → InCone1b h → P h)
    (h2  : ∀ h, PosSpecies h → InCone2 h → P h)
    (h3  : ∀ h, PosSpecies h → InCone3 h → P h) :
    ∀ h, PosSpecies h → P h := by
  intro h hp
  rcases four_cones_cover_pos_orthant h with c1a | c1b | c1c | c2 | c2p | c3
  · exact h1a h hp c1a
  · exact h1b h hp c1b
  · exact hSym h hp (h1b (sigmaH h) (sigmaH_preserves_pos hp) c1c)
  · exact h2 h hp c2
  · exact hSym h hp (h2 (sigmaH h) (sigmaH_preserves_pos hp) c2p)
  · exact h3 h hp c3

/-- Linear shifted reparametrization for Cone 1a:
    KS0 = K + v5, FS2 = F + v7 with v5 >= 0, v7 >= 0 and all 7 base coordinates > 0. -/
theorem cone1a_param_sound {h : SpeciesVec K} (hc : InCone1a h) :
    ∃ v5 v7 : K, (𝟎 ≤ᶠ v5) ∧ (𝟎 ≤ᶠ v7) ∧ h.KS0 = h.Ke +ᶠ v5 ∧ h.FS2 = h.Fe +ᶠ v7 := by
  refine ⟨h.KS0 -ᶠ h.Ke, h.FS2 -ᶠ h.Fe, sub_nonneg_of_le hc.1, sub_nonneg_of_le hc.2, ?_, ?_⟩
  · rw [add_comm, sub_add_cancel]
  · rw [add_comm, sub_add_cancel]

/-- Linear shifted reparametrization for Cone 1b:
    K = KS0 + v3, FS2 = F + v7, S2 = S0 + v2 with v3 > 0, v7 >= 0, v2 >= 0. -/
theorem cone1b_param_sound {h : SpeciesVec K} (hc : InCone1b h) :
    ∃ v3 v7 v2 : K, (𝟎 <ᶠ v3) ∧ (𝟎 ≤ᶠ v7) ∧ (𝟎 ≤ᶠ v2) ∧
      h.Ke = h.KS0 +ᶠ v3 ∧ h.FS2 = h.Fe +ᶠ v7 ∧ h.S2 = h.S0 +ᶠ v2 := by
  refine ⟨h.Ke -ᶠ h.KS0, h.FS2 -ᶠ h.Fe, h.S2 -ᶠ h.S0,
    sub_pos_of_lt hc.1, sub_nonneg_of_le hc.2.1, sub_nonneg_of_le hc.2.2, ?_, ?_, ?_⟩
  · rw [add_comm, sub_add_cancel]
  · rw [add_comm, sub_add_cancel]
  · rw [add_comm, sub_add_cancel]

/-- Linear shifted reparametrization for Cone 2:
    K = KS0 + v3, FS2 = F + v7, S0 = S2 + v0 with v3 > 0, v0 > 0, v7 >= 0. -/
theorem cone2_param_sound {h : SpeciesVec K} (hc : InCone2 h) :
    ∃ v3 v7 v0 : K, (𝟎 <ᶠ v3) ∧ (𝟎 ≤ᶠ v7) ∧ (𝟎 <ᶠ v0) ∧
      h.Ke = h.KS0 +ᶠ v3 ∧ h.FS2 = h.Fe +ᶠ v7 ∧ h.S0 = h.S2 +ᶠ v0 := by
  refine ⟨h.Ke -ᶠ h.KS0, h.FS2 -ᶠ h.Fe, h.S0 -ᶠ h.S2,
    sub_pos_of_lt hc.1, sub_nonneg_of_le hc.2.1, sub_pos_of_lt hc.2.2, ?_, ?_, ?_⟩
  · rw [add_comm, sub_add_cancel]
  · rw [add_comm, sub_add_cancel]
  · rw [add_comm, sub_add_cancel]

/-- Linear shifted reparametrization for Cone 3:
    K = KS0 + v3, F = FS2 + v4 with v3 > 0 and v4 > 0 (all 9 shifted coordinates strictly positive). -/
theorem cone3_param_sound {h : SpeciesVec K} (hc : InCone3 h) :
    ∃ v3 v4 : K, (𝟎 <ᶠ v3) ∧ (𝟎 <ᶠ v4) ∧ h.Ke = h.KS0 +ᶠ v3 ∧ h.Fe = h.FS2 +ᶠ v4 := by
  refine ⟨h.Ke -ᶠ h.KS0, h.Fe -ᶠ h.FS2, sub_pos_of_lt hc.1, sub_pos_of_lt hc.2, ?_, ?_⟩
  · rw [add_comm, sub_add_cancel]
  · rw [add_comm, sub_add_cancel]

end ConeCover

end MapkHopfCert
