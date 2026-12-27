/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.

Pure Zero-Mathlib Lean 4.36.0 linearly ordered field interface, finite sum
calculus, and concrete exact rational instantiation `RatQ`.
-/

namespace MapkHopfCert

universe u

/-- Abstract linearly ordered field interface over any carrier `K`. -/
class LinOrderedField (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  le : K → K → Prop
  lt : K → K → Prop
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  zero_add : ∀ a : K, add zero a = a
  add_comm : ∀ a b : K, add a b = add b a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : K, mul one a = a
  mul_comm : ∀ a b : K, mul a b = mul b a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ {a : K}, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero
  le_refl : ∀ a : K, le a a
  le_trans : ∀ {a b c : K}, le a b → le b c → le a c
  le_antisymm : ∀ {a b : K}, le a b → le b a → a = b
  le_total : ∀ a b : K, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b : K, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ {a b : K}, le a b → ∀ c : K, le (add c a) (add c b)
  mul_nonneg : ∀ {a b : K}, le zero a → le zero b → le zero (mul a b)

section FieldOps

variable {K : Type u} [LinOrderedField K]

def fZero : K := LinOrderedField.zero
def fOne : K := LinOrderedField.one
def fAdd (a b : K) : K := LinOrderedField.add a b
def fNeg (a : K) : K := LinOrderedField.neg a
def fSub (a b : K) : K := fAdd a (fNeg b)
def fMul (a b : K) : K := LinOrderedField.mul a b
def fInv (a : K) : K := LinOrderedField.inv a
def fDiv (a b : K) : K := fMul a (fInv b)
def fLe (a b : K) : Prop := LinOrderedField.le a b
def fLt (a b : K) : Prop := LinOrderedField.lt a b

scoped notation "𝟎" => fZero
scoped notation "𝟏" => fOne
scoped infixl:65 " +ᶠ " => fAdd
scoped prefix:75 "negF " => fNeg
scoped infixl:65 " -ᶠ " => fSub
scoped infixl:70 " *ᶠ " => fMul
scoped postfix:max "⁻¹ᶠ" => fInv
scoped infixl:70 " /ᶠ " => fDiv
scoped infix:50 " ≤ᶠ " => fLe
scoped infix:50 " <ᶠ " => fLt

def natCastK : Nat → K
  | 0 => 𝟎
  | n + 1 => natCastK n +ᶠ 𝟏

theorem add_assoc (a b c : K) : (a +ᶠ b) +ᶠ c = a +ᶠ (b +ᶠ c) := LinOrderedField.add_assoc a b c
theorem zero_add (a : K) : 𝟎 +ᶠ a = a := LinOrderedField.zero_add a
theorem add_comm (a b : K) : a +ᶠ b = b +ᶠ a := LinOrderedField.add_comm a b
theorem add_left_neg (a : K) : (negF a) +ᶠ a = 𝟎 := LinOrderedField.add_left_neg a
theorem add_zero (a : K) : a +ᶠ 𝟎 = a := by rw [add_comm, zero_add]
theorem add_right_neg (a : K) : a +ᶠ (negF a) = 𝟎 := by rw [add_comm, add_left_neg]
theorem mul_assoc (a b c : K) : (a *ᶠ b) *ᶠ c = a *ᶠ (b *ᶠ c) := LinOrderedField.mul_assoc a b c
theorem one_mul (a : K) : 𝟏 *ᶠ a = a := LinOrderedField.one_mul a
theorem mul_comm (a b : K) : a *ᶠ b = b *ᶠ a := LinOrderedField.mul_comm a b
theorem mul_one (a : K) : a *ᶠ 𝟏 = a := by rw [mul_comm, one_mul]
theorem left_distrib (a b c : K) : a *ᶠ (b +ᶠ c) = (a *ᶠ b) +ᶠ (a *ᶠ c) :=
  LinOrderedField.left_distrib a b c
theorem right_distrib (a b c : K) : (a +ᶠ b) *ᶠ c = (a *ᶠ c) +ᶠ (b *ᶠ c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]
theorem zero_ne_one : (𝟎 : K) ≠ 𝟏 := LinOrderedField.zero_ne_one
theorem mul_inv_cancel {a : K} (h : a ≠ 𝟎) : a *ᶠ a⁻¹ᶠ = 𝟏 := LinOrderedField.mul_inv_cancel h
theorem inv_mul_cancel {a : K} (h : a ≠ 𝟎) : a⁻¹ᶠ *ᶠ a = 𝟏 := by rw [mul_comm, mul_inv_cancel h]

theorem add_left_cancel {a b c : K} (h : a +ᶠ b = a +ᶠ c) : b = c := by
  have h1 : (negF a) +ᶠ (a +ᶠ b) = (negF a) +ᶠ (a +ᶠ c) := congrArg (fAdd (negF a)) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : a +ᶠ c = b +ᶠ c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem neg_eq_of_add_eq_zero {a b : K} (h : a +ᶠ b = 𝟎) : negF a = b := by
  apply add_left_cancel (a := a)
  rw [add_right_neg, h]

theorem neg_zero : (negF (𝟎 : K)) = 𝟎 := neg_eq_of_add_eq_zero (zero_add 𝟎)

theorem neg_neg (a : K) : negF (negF a) = a := neg_eq_of_add_eq_zero (add_left_neg a)

theorem neg_add (a b : K) : negF (a +ᶠ b) = (negF a) +ᶠ (negF b) := by
  apply neg_eq_of_add_eq_zero
  calc (a +ᶠ b) +ᶠ ((negF a) +ᶠ (negF b))
      = (a +ᶠ (negF a)) +ᶠ (b +ᶠ (negF b)) := by
          rw [add_assoc, ← add_assoc b (negF a) (negF b), add_comm b (negF a),
              add_assoc (negF a) b (negF b), ← add_assoc]
    _ = 𝟎 +ᶠ 𝟎 := by rw [add_right_neg, add_right_neg]
    _ = 𝟎 := zero_add 𝟎

theorem sub_self (a : K) : a -ᶠ a = 𝟎 := add_right_neg a
theorem sub_zero (a : K) : a -ᶠ 𝟎 = a := by unfold fSub; rw [neg_zero, add_zero]
theorem zero_sub (a : K) : 𝟎 -ᶠ a = negF a := zero_add (negF a)
theorem add_sub_cancel (a b : K) : (a +ᶠ b) -ᶠ b = a := by
  unfold fSub; rw [add_assoc, add_right_neg, add_zero]
theorem sub_add_cancel (a b : K) : (a -ᶠ b) +ᶠ b = a := by
  unfold fSub; rw [add_assoc, add_left_neg, add_zero]
theorem sub_add_eq_sub_sub (a b c : K) : a -ᶠ (b +ᶠ c) = (a -ᶠ b) -ᶠ c := by
  unfold fSub; rw [neg_add, ← add_assoc]

theorem mul_zero (a : K) : a *ᶠ 𝟎 = 𝟎 := by
  apply add_left_cancel (a := a *ᶠ 𝟎)
  rw [← left_distrib, zero_add, add_zero]

theorem zero_mul (a : K) : 𝟎 *ᶠ a = 𝟎 := by rw [mul_comm, mul_zero]

theorem mul_neg (a b : K) : a *ᶠ (negF b) = negF (a *ᶠ b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : K) : (negF a) *ᶠ b = negF (a *ᶠ b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_mul_neg (a b : K) : (negF a) *ᶠ (negF b) = a *ᶠ b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem mul_sub (a b c : K) : a *ᶠ (b -ᶠ c) = (a *ᶠ b) -ᶠ (a *ᶠ c) := by
  unfold fSub; rw [left_distrib, mul_neg]

theorem sub_mul (a b c : K) : (a -ᶠ b) *ᶠ c = (a *ᶠ c) -ᶠ (b *ᶠ c) := by
  unfold fSub; rw [right_distrib, neg_mul]

theorem le_refl (a : K) : a ≤ᶠ a := LinOrderedField.le_refl a
theorem le_trans {a b c : K} (h1 : a ≤ᶠ b) (h2 : b ≤ᶠ c) : a ≤ᶠ c :=
  LinOrderedField.le_trans h1 h2
theorem le_antisymm {a b : K} (h1 : a ≤ᶠ b) (h2 : b ≤ᶠ a) : a = b :=
  LinOrderedField.le_antisymm h1 h2
theorem le_total (a b : K) : a ≤ᶠ b ∨ b ≤ᶠ a := LinOrderedField.le_total a b
theorem lt_iff_le_not_le (a b : K) : a <ᶠ b ↔ a ≤ᶠ b ∧ ¬ (b ≤ᶠ a) :=
  LinOrderedField.lt_iff_le_not_le a b

theorem le_of_lt {a b : K} (h : a <ᶠ b) : a ≤ᶠ b := ((lt_iff_le_not_le a b).mp h).1
theorem not_le_of_lt {a b : K} (h : a <ᶠ b) : ¬ (b ≤ᶠ a) := ((lt_iff_le_not_le a b).mp h).2
theorem ne_of_lt {a b : K} (h : a <ᶠ b) : a ≠ b := fun heq => not_le_of_lt h (heq ▸ le_refl a)
theorem ne_of_gt {a b : K} (h : a <ᶠ b) : b ≠ a := (ne_of_lt h).symm

theorem lt_of_le_of_ne {a b : K} (hle : a ≤ᶠ b) (hne : a ≠ b) : a <ᶠ b :=
  (lt_iff_le_not_le a b).mpr ⟨hle, fun hba => hne (le_antisymm hle hba)⟩

theorem lt_or_eq_of_le {a b : K} (h : a ≤ᶠ b) : a <ᶠ b ∨ a = b :=
  match Classical.em (a = b) with
  | Or.inl heq => Or.inr heq
  | Or.inr hne => Or.inl (lt_of_le_of_ne h hne)

theorem lt_of_le_of_lt {a b c : K} (h1 : a ≤ᶠ b) (h2 : b <ᶠ c) : a <ᶠ c :=
  (lt_iff_le_not_le a c).mpr
    ⟨le_trans h1 (le_of_lt h2), fun hca => not_le_of_lt h2 (le_trans hca h1)⟩

theorem lt_of_lt_of_le {a b c : K} (h1 : a <ᶠ b) (h2 : b ≤ᶠ c) : a <ᶠ c :=
  (lt_iff_le_not_le a c).mpr
    ⟨le_trans (le_of_lt h1) h2, fun hca => not_le_of_lt h1 (le_trans h2 hca)⟩

theorem lt_trans {a b c : K} (h1 : a <ᶠ b) (h2 : b <ᶠ c) : a <ᶠ c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem add_le_add_left {a b : K} (h : a ≤ᶠ b) (c : K) : c +ᶠ a ≤ᶠ c +ᶠ b :=
  LinOrderedField.add_le_add_left h c

theorem add_le_add_right {a b : K} (h : a ≤ᶠ b) (c : K) : a +ᶠ c ≤ᶠ b +ᶠ c := by
  rw [add_comm a c, add_comm b c]; exact add_le_add_left h c

theorem add_le_add {a b c d : K} (h1 : a ≤ᶠ b) (h2 : c ≤ᶠ d) : a +ᶠ c ≤ᶠ b +ᶠ d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_nonneg {a b : K} (ha : 𝟎 ≤ᶠ a) (hb : 𝟎 ≤ᶠ b) : 𝟎 ≤ᶠ a +ᶠ b := by
  have h := add_le_add ha hb
  rwa [zero_add] at h

theorem le_add_of_nonneg_right {a b : K} (hb : 𝟎 ≤ᶠ b) : a ≤ᶠ a +ᶠ b := by
  have h := add_le_add_left hb a
  rwa [add_zero] at h

theorem le_add_of_nonneg_left {a b : K} (ha : 𝟎 ≤ᶠ a) : b ≤ᶠ a +ᶠ b := by
  rw [add_comm]; exact le_add_of_nonneg_right ha

theorem add_lt_add_left {a b : K} (h : a <ᶠ b) (c : K) : c +ᶠ a <ᶠ c +ᶠ b := by
  apply lt_of_le_of_ne (add_le_add_left (le_of_lt h) c)
  intro heq
  exact ne_of_lt h (add_left_cancel heq)

theorem add_lt_add_right {a b : K} (h : a <ᶠ b) (c : K) : a +ᶠ c <ᶠ b +ᶠ c := by
  rw [add_comm a c, add_comm b c]; exact add_lt_add_left h c

theorem add_lt_add_of_le_of_lt {a b c d : K} (h1 : a ≤ᶠ b) (h2 : c <ᶠ d) : a +ᶠ c <ᶠ b +ᶠ d :=
  lt_of_le_of_lt (add_le_add_right h1 c) (add_lt_add_left h2 b)

theorem add_lt_add_of_lt_of_le {a b c d : K} (h1 : a <ᶠ b) (h2 : c ≤ᶠ d) : a +ᶠ c <ᶠ b +ᶠ d :=
  lt_of_lt_of_le (add_lt_add_right h1 c) (add_le_add_left h2 b)

theorem sub_nonneg_of_le {a b : K} (h : a ≤ᶠ b) : 𝟎 ≤ᶠ b -ᶠ a := by
  have h1 := add_le_add_right h (negF a)
  rwa [add_right_neg] at h1

theorem le_of_sub_nonneg {a b : K} (h : 𝟎 ≤ᶠ b -ᶠ a) : a ≤ᶠ b := by
  have h1 := add_le_add_right h a
  rw [zero_add, sub_add_cancel] at h1
  exact h1

theorem sub_pos_of_lt {a b : K} (h : a <ᶠ b) : 𝟎 <ᶠ b -ᶠ a := by
  have h1 := add_lt_add_right h (negF a)
  rwa [add_right_neg] at h1

theorem lt_of_sub_pos {a b : K} (h : 𝟎 <ᶠ b -ᶠ a) : a <ᶠ b := by
  have h1 := add_lt_add_right h a
  rw [zero_add, sub_add_cancel] at h1
  exact h1

theorem sub_le_sub_left {a b : K} (h : a ≤ᶠ b) (c : K) : c -ᶠ b ≤ᶠ c -ᶠ a := by
  apply le_of_sub_nonneg
  have h1 : (c -ᶠ a) -ᶠ (c -ᶠ b) = b -ᶠ a := by
    unfold fSub
    rw [neg_add, neg_neg, add_comm (negF c) b, ← add_assoc, add_assoc c (negF a) b,
        add_comm (negF a) b, add_assoc c (b +ᶠ negF a) (negF c),
        add_comm (b +ᶠ negF a) (negF c), ← add_assoc, add_right_neg, zero_add]
  rw [h1]
  exact sub_nonneg_of_le h

theorem sub_le_sub_right {a b : K} (h : a ≤ᶠ b) (c : K) : a -ᶠ c ≤ᶠ b -ᶠ c :=
  add_le_add_right h (negF c)

theorem neg_nonneg_of_nonpos {a : K} (h : a ≤ᶠ 𝟎) : 𝟎 ≤ᶠ negF a := by
  have h1 := sub_nonneg_of_le h
  rwa [zero_sub] at h1

theorem neg_nonpos_of_nonneg {a : K} (h : 𝟎 ≤ᶠ a) : negF a ≤ᶠ 𝟎 := by
  have h1 := add_le_add_right h (negF a)
  rwa [zero_add, add_right_neg] at h1

theorem mul_nonneg {a b : K} (ha : 𝟎 ≤ᶠ a) (hb : 𝟎 ≤ᶠ b) : 𝟎 ≤ᶠ a *ᶠ b :=
  LinOrderedField.mul_nonneg ha hb

theorem square_nonneg (a : K) : 𝟎 ≤ᶠ a *ᶠ a := by
  cases le_total 𝟎 a with
  | inl h => exact mul_nonneg h h
  | inr h =>
    have hn : 𝟎 ≤ᶠ negF a := neg_nonneg_of_nonpos h
    have hsq := mul_nonneg hn hn
    rwa [neg_mul_neg] at hsq

theorem zero_le_one : (𝟎 : K) ≤ᶠ 𝟏 := by
  have h := square_nonneg (𝟏 : K)
  rwa [mul_one] at h

theorem zero_lt_one : (𝟎 : K) <ᶠ 𝟏 :=
  lt_of_le_of_ne zero_le_one zero_ne_one

theorem zero_lt_two : (𝟎 : K) <ᶠ 𝟏 +ᶠ 𝟏 := by
  have h := add_lt_add_of_le_of_lt (zero_le_one (K := K)) (zero_lt_one (K := K))
  rwa [zero_add] at h

theorem mul_le_mul_of_nonneg_left {a b c : K} (h : a ≤ᶠ b) (hc : 𝟎 ≤ᶠ c) :
    c *ᶠ a ≤ᶠ c *ᶠ b := by
  apply le_of_sub_nonneg
  rw [← mul_sub]
  exact mul_nonneg hc (sub_nonneg_of_le h)

theorem mul_le_mul_of_nonneg_right {a b c : K} (h : a ≤ᶠ b) (hc : 𝟎 ≤ᶠ c) :
    a *ᶠ c ≤ᶠ b *ᶠ c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_pos {a b : K} (ha : 𝟎 <ᶠ a) (hb : 𝟎 <ᶠ b) : 𝟎 <ᶠ a *ᶠ b := by
  apply lt_of_le_of_ne (mul_nonneg (le_of_lt ha) (le_of_lt hb))
  intro heq
  have hzero : a *ᶠ b = 𝟎 := heq.symm
  have hinv : a⁻¹ᶠ *ᶠ (a *ᶠ b) = a⁻¹ᶠ *ᶠ 𝟎 := congrArg (fun x => a⁻¹ᶠ *ᶠ x) hzero
  rw [← mul_assoc, inv_mul_cancel (ne_of_gt ha), one_mul, mul_zero] at hinv
  exact ne_of_gt hb hinv

theorem mul_lt_mul_of_pos_left {a b c : K} (h : a <ᶠ b) (hc : 𝟎 <ᶠ c) :
    c *ᶠ a <ᶠ c *ᶠ b := by
  apply lt_of_sub_pos
  rw [← mul_sub]
  exact mul_pos hc (sub_pos_of_lt h)

theorem mul_lt_mul_of_pos_right {a b c : K} (h : a <ᶠ b) (hc : 𝟎 <ᶠ c) :
    a *ᶠ c <ᶠ b *ᶠ c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem inv_pos {a : K} (ha : 𝟎 <ᶠ a) : 𝟎 <ᶠ a⁻¹ᶠ := by
  cases le_total (𝟎 : K) a⁻¹ᶠ with
  | inl hle =>
    apply lt_of_le_of_ne hle
    intro heq
    have h1 := mul_inv_cancel (ne_of_gt ha)
    rw [← heq, mul_zero] at h1
    exact zero_ne_one h1
  | inr hle =>
    have hn : 𝟎 ≤ᶠ negF a⁻¹ᶠ := neg_nonneg_of_nonpos hle
    have hprod : 𝟎 ≤ᶠ a *ᶠ (negF a⁻¹ᶠ) := mul_nonneg (le_of_lt ha) hn
    rw [mul_neg, mul_inv_cancel (ne_of_gt ha)] at hprod
    have h1 : (𝟏 : K) ≤ᶠ 𝟎 := by
      have h2 := add_le_add_right hprod 𝟏
      rwa [zero_add, add_left_neg] at h2
    exact False.elim (not_le_of_lt zero_lt_one h1)

theorem inv_nonneg {a : K} (ha : 𝟎 ≤ᶠ a) : 𝟎 ≤ᶠ a⁻¹ᶠ := by
  cases lt_or_eq_of_le ha with
  | inl hlt => exact le_of_lt (inv_pos hlt)
  | inr heq =>
    have hz : (𝟎 : K)⁻¹ᶠ = 𝟎 := LinOrderedField.inv_zero
    rw [← heq, hz]; exact le_refl 𝟎

theorem inv_lt_inv_of_lt {a b : K} (ha : 𝟎 <ᶠ a) (hab : a <ᶠ b) : b⁻¹ᶠ <ᶠ a⁻¹ᶠ := by
  have hb : 𝟎 <ᶠ b := lt_trans ha hab
  have h1 : b⁻¹ᶠ *ᶠ a <ᶠ b⁻¹ᶠ *ᶠ b := mul_lt_mul_of_pos_left hab (inv_pos hb)
  rw [inv_mul_cancel (ne_of_gt hb)] at h1
  have h2 : (b⁻¹ᶠ *ᶠ a) *ᶠ a⁻¹ᶠ <ᶠ 𝟏 *ᶠ a⁻¹ᶠ := mul_lt_mul_of_pos_right h1 (inv_pos ha)
  rw [mul_assoc, mul_inv_cancel (ne_of_gt ha), mul_one, one_mul] at h2
  exact h2

theorem div_le_iff_le_mul {a b c : K} (hc : 𝟎 <ᶠ c) : a /ᶠ c ≤ᶠ b ↔ a ≤ᶠ b *ᶠ c := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    unfold fDiv at h1
    rw [mul_assoc, inv_mul_cancel (ne_of_gt hc), mul_one] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [mul_assoc, mul_inv_cancel (ne_of_gt hc), mul_one] at h1
    exact h1

theorem div_lt_iff_lt_mul {a b c : K} (hc : 𝟎 <ᶠ c) : a /ᶠ c <ᶠ b ↔ a <ᶠ b *ᶠ c := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hc
    unfold fDiv at h1
    rw [mul_assoc, inv_mul_cancel (ne_of_gt hc), mul_one] at h1
    exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right h (inv_pos hc)
    rw [mul_assoc, mul_inv_cancel (ne_of_gt hc), mul_one] at h1
    exact h1

theorem natCastK_nonneg (n : Nat) : (𝟎 : K) ≤ᶠ natCastK n := by
  induction n with
  | zero => exact le_refl 𝟎
  | succ k ih => exact add_nonneg ih zero_le_one

theorem natCastK_pos {n : Nat} (hn : 0 < n) : (𝟎 : K) <ᶠ natCastK n := by
  cases n with
  | zero => cases hn
  | succ k =>
    have h := add_lt_add_of_le_of_lt (natCastK_nonneg (K := K) k) (zero_lt_one (K := K))
    rwa [zero_add] at h

theorem natCastK_add (a b : Nat) : (natCastK (a + b) : K) = natCastK a +ᶠ natCastK b := by
  induction b with
  | zero => simp [natCastK, add_zero]
  | succ k ih =>
    change natCastK ((a + k) + 1) = natCastK a +ᶠ (natCastK k +ᶠ 𝟏)
    simp only [natCastK, ih, add_assoc]

theorem natCastK_mul (a b : Nat) : (natCastK (a * b) : K) = natCastK a *ᶠ natCastK b := by
  induction b with
  | zero => simp [natCastK, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, natCastK_add, ih]
    simp only [natCastK, left_distrib, mul_one]

theorem natCastK_mono {a b : Nat} (h : a ≤ b) : (natCastK a : K) ≤ᶠ natCastK b := by
  have hk : ∃ d, b = a + d := ⟨b - a, (Nat.add_sub_of_le h).symm⟩
  rcases hk with ⟨d, rfl⟩
  rw [natCastK_add]
  exact le_add_of_nonneg_right (natCastK_nonneg d)

theorem natCastK_strictMono {a b : Nat} (h : a < b) : (natCastK a : K) <ᶠ natCastK b := by
  have hk : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
  rcases hk with ⟨d, rfl⟩
  rw [natCastK_add]
  have hpos : (𝟎 : K) <ᶠ natCastK (d + 1) := natCastK_pos (Nat.succ_pos d)
  have h1 := add_lt_add_left hpos (natCastK a)
  rwa [add_zero] at h1

/-- Classical minimum in any linearly ordered field. -/
noncomputable def minK (a b : K) : K :=
  if Classical.propDecidable (a ≤ᶠ b) |>.decide then a else b

/-- Classical maximum in any linearly ordered field. -/
noncomputable def maxK (a b : K) : K :=
  if Classical.propDecidable (a ≤ᶠ b) |>.decide then b else a

theorem minK_le_left (a b : K) : minK a b ≤ᶠ a := by
  unfold minK
  by_cases h : a ≤ᶠ b
  · simp [h, le_refl]
  · simp [h]
    cases le_total a b with
    | inl hab => exact False.elim (h hab)
    | inr hba => exact hba

theorem minK_le_right (a b : K) : minK a b ≤ᶠ b := by
  unfold minK
  by_cases h : a ≤ᶠ b
  · simp [h]
  · simp [h, le_refl]

theorem le_minK {c a b : K} (ha : c ≤ᶠ a) (hb : c ≤ᶠ b) : c ≤ᶠ minK a b := by
  unfold minK
  by_cases h : a ≤ᶠ b
  · simp [h, ha]
  · simp [h, hb]

theorem minK_eq_left {a b : K} (h : a ≤ᶠ b) : minK a b = a := by
  unfold minK; simp [h]

theorem minK_eq_right {a b : K} (h : b ≤ᶠ a) : minK a b = b := by
  unfold minK
  by_cases hab : a ≤ᶠ b
  · simp [le_antisymm hab h]
  · simp [hab]

theorem le_maxK_left (a b : K) : a ≤ᶠ maxK a b := by
  unfold maxK
  by_cases h : a ≤ᶠ b
  · simp [h]
  · simp [h, le_refl]

theorem le_maxK_right (a b : K) : b ≤ᶠ maxK a b := by
  unfold maxK
  by_cases h : a ≤ᶠ b
  · simp [h, le_refl]
  · simp [h]
    cases le_total a b with
    | inl hab => exact False.elim (h hab)
    | inr hba => exact hba

theorem maxK_le {a b c : K} (ha : a ≤ᶠ c) (hb : b ≤ᶠ c) : maxK a b ≤ᶠ c := by
  unfold maxK
  by_cases h : a ≤ᶠ b
  · simp [h, hb]
  · simp [h, ha]

end FieldOps

/-! ### Finite Sum Calculus over `Fin n` -/

section FinSum

variable {K : Type u} [LinOrderedField K]

open scoped MapkHopfCert

/-- Finite sum `∑_{i : Fin n} f i` defined recursively without Mathlib. -/
def finSum : (n : Nat) → (Fin n → K) → K
  | 0, _ => 𝟎
  | n + 1, f => finSum n (fun i => f i.castSucc) +ᶠ f (Fin.last n)

theorem finSum_zero (f : Fin 0 → K) : finSum 0 f = 𝟎 := rfl

theorem finSum_succ (n : Nat) (f : Fin (n + 1) → K) :
    finSum (n + 1) f = finSum n (fun i => f i.castSucc) +ᶠ f (Fin.last n) := rfl

theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum_succ]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finSum_const_zero (n : Nat) : finSum n (fun _ => (𝟎 : K)) = 𝟎 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSum_succ, ih, zero_add]

theorem finSum_add {n : Nat} (f g : Fin n → K) :
    finSum n (fun i => f i +ᶠ g i) = finSum n f +ᶠ finSum n g := by
  induction n with
  | zero => simp only [finSum_zero, zero_add]
  | succ k ih =>
    simp only [finSum_succ]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    calc (finSum k (fun i => f i.castSucc) +ᶠ finSum k (fun i => g i.castSucc)) +ᶠ
            (f (Fin.last k) +ᶠ g (Fin.last k))
        = (finSum k (fun i => f i.castSucc) +ᶠ f (Fin.last k)) +ᶠ
          (finSum k (fun i => g i.castSucc) +ᶠ g (Fin.last k)) := by
            rw [add_assoc, ← add_assoc (finSum k (fun i => g i.castSucc)) (f (Fin.last k)),
                add_comm (finSum k (fun i => g i.castSucc)) (f (Fin.last k)),
                add_assoc (f (Fin.last k)), ← add_assoc]

theorem finSum_neg {n : Nat} (f : Fin n → K) :
    finSum n (fun i => negF (f i)) = negF (finSum n f) := by
  induction n with
  | zero => simp only [finSum_zero, neg_zero]
  | succ k ih =>
    simp only [finSum_succ]
    rw [ih (fun i => f i.castSucc), neg_add]

theorem finSum_sub {n : Nat} (f g : Fin n → K) :
    finSum n (fun i => f i -ᶠ g i) = finSum n f -ᶠ finSum n g := by
  unfold fSub
  rw [finSum_add, finSum_neg]

theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    finSum n (fun i => c *ᶠ f i) = c *ᶠ finSum n f := by
  induction n with
  | zero => simp only [finSum_zero, mul_zero]
  | succ k ih =>
    simp only [finSum_succ]
    rw [ih (fun i => f i.castSucc), left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    finSum n (fun i => f i *ᶠ c) = finSum n f *ᶠ c := by
  induction n with
  | zero => simp only [finSum_zero, zero_mul]
  | succ k ih =>
    simp only [finSum_succ]
    rw [ih (fun i => f i.castSucc), right_distrib]

theorem finSum_nonneg {n : Nat} {f : Fin n → K} (h : ∀ i, 𝟎 ≤ᶠ f i) :
    𝟎 ≤ᶠ finSum n f := by
  induction n with
  | zero => exact le_refl 𝟎
  | succ k ih =>
    simp only [finSum_succ]
    exact add_nonneg (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem finSum_le_finSum {n : Nat} {f g : Fin n → K} (h : ∀ i, f i ≤ᶠ g i) :
    finSum n f ≤ᶠ finSum n g := by
  induction n with
  | zero => exact le_refl 𝟎
  | succ k ih =>
    simp only [finSum_succ]
    exact add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem finSum_swap {n m : Nat} (f : Fin n → Fin m → K) :
    finSum n (fun i => finSum m (fun j => f i j)) =
    finSum m (fun j => finSum n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [finSum_zero]
    symm
    exact finSum_const_zero m
  | succ k ih =>
    simp only [finSum_succ]
    rw [ih (fun i j => f i.castSucc j), ← finSum_add]

theorem finSum_split_pred {n : Nat} (P : Fin n → Prop) [DecidablePred P] (f : Fin n → K) :
    finSum n f =
      finSum n (fun i => if P i then f i else 𝟎) +ᶠ
      finSum n (fun i => if P i then 𝟎 else f i) := by
  rw [← finSum_add]
  apply finSum_congr
  intro i
  by_cases h : P i
  · simp [h, add_zero]
  · simp [h, zero_add]

theorem finSum_ite_le {n : Nat} (P : Fin n → Prop) [DecidablePred P] {f : Fin n → K}
    (hf : ∀ i, 𝟎 ≤ᶠ f i) :
    finSum n (fun i => if P i then f i else 𝟎) ≤ᶠ finSum n f := by
  apply finSum_le_finSum
  intro i
  by_cases h : P i
  · simp [h, le_refl]
  · simp [h, hf i]

theorem finSum_single_le {n : Nat} {f : Fin n → K} (hf : ∀ i, 𝟎 ≤ᶠ f i) (idx : Fin n) :
    f idx ≤ᶠ finSum n f := by
  induction n with
  | zero => exact Fin.elim0 idx
  | succ k ih =>
    simp only [finSum_succ]
    exact Fin.lastCases (motive := fun x => f x ≤ᶠ finSum k (fun i => f i.castSucc) +ᶠ f (Fin.last k))
      (le_add_of_nonneg_left (finSum_nonneg (fun i => hf i.castSucc)))
      (fun i => le_trans (ih (fun j => hf j.castSucc) i) (le_add_of_nonneg_right (hf (Fin.last k))))
      idx

theorem finSum_single_eq {n : Nat} (f : Fin n → K) (idx : Fin n)
    (hzero : ∀ i, i ≠ idx → f i = 𝟎) :
    finSum n f = f idx := by
  induction n with
  | zero => exact Fin.elim0 idx
  | succ k ih =>
    simp only [finSum_succ]
    refine Fin.lastCases (motive := fun x =>
        (∀ i, i ≠ x → f i = 𝟎) →
        finSum k (fun i => f i.castSucc) +ᶠ f (Fin.last k) = f x)
      (fun hz => by
        have hsum : finSum k (fun i => f i.castSucc) = 𝟎 := by
          rw [finSum_congr (fun i => hz i.castSucc (Fin.castSucc_lt_last i |> Fin.ne_of_lt))]
          exact finSum_const_zero k
        rw [hsum, zero_add])
      (fun j hz => by
        have hlast : f (Fin.last k) = 𝟎 := hz (Fin.last k) (Fin.ne_of_gt (Fin.castSucc_lt_last j))
        have hprev : finSum k (fun i => f i.castSucc) = f j.castSucc :=
          ih (fun i => f i.castSucc) j (fun i hi => hz i.castSucc (fun heq => hi (Fin.castSucc_inj.mp heq)))
        rw [hprev, hlast, add_zero])
      idx hzero

/-- Strict prefix sum `∑_{τ < t} f τ` over `Fin T`. -/
def prefixSum {T : Nat} (t : Nat) (f : Fin T → K) : K :=
  finSum T (fun τ => if τ.val < t then f τ else 𝟎)

theorem prefixSum_zero {T : Nat} (f : Fin T → K) : prefixSum 0 f = 𝟎 := by
  unfold prefixSum
  have h0 : finSum T (fun τ => if τ.val < 0 then f τ else 𝟎) = finSum T (fun _ => (𝟎 : K)) :=
    finSum_congr (fun τ => by simp)
  rw [h0]
  exact finSum_const_zero T

theorem prefixSum_succ {T : Nat} (t : Fin T) (f : Fin T → K) :
    prefixSum (t.val + 1) f = prefixSum t.val f +ᶠ f t := by
  unfold prefixSum
  have hsplit :
      finSum T (fun τ => if τ.val < t.val + 1 then f τ else 𝟎) =
      finSum T (fun τ => (if τ.val < t.val then f τ else 𝟎) +ᶠ (if τ = t then f τ else 𝟎)) := by
    apply finSum_congr
    intro τ
    by_cases hlt : τ.val < t.val
    · have hlt1 : τ.val < t.val + 1 := Nat.lt_succ_of_lt hlt
      have hne : τ ≠ t := fun heq => Nat.ne_of_lt hlt (congrArg Fin.val heq)
      simp [hlt, hlt1, hne, add_zero]
    · by_cases heq : τ = t
      · subst heq
        simp [zero_add]
      · have hnot : ¬ (τ.val < t.val + 1) := by
          intro h1
          have hle : τ.val ≤ t.val := Nat.lt_succ_iff.mp h1
          have hge : t.val ≤ τ.val := Nat.le_of_not_lt hlt
          exact heq (Fin.ext (Nat.le_antisymm hle hge))
        simp [hlt, heq, hnot, zero_add]
  rw [hsplit, finSum_add]
  have hsingle : finSum T (fun τ => if τ = t then f τ else 𝟎) = f t := by
    have h1 := finSum_single_eq (fun τ => if τ = t then f τ else 𝟎) t
      (fun i hi => by simp [hi])
    simpa using h1
  rw [hsingle]

theorem prefixSum_full {T : Nat} (f : Fin T → K) : prefixSum T f = finSum T f := by
  unfold prefixSum
  exact finSum_congr (fun τ => by simp [τ.isLt])

theorem prefixSum_nonneg {T : Nat} (t : Nat) {f : Fin T → K} (hf : ∀ τ, 𝟎 ≤ᶠ f τ) :
    𝟎 ≤ᶠ prefixSum t f := by
  unfold prefixSum
  apply finSum_nonneg
  intro τ
  by_cases h : τ.val < t
  · simp [h, hf τ]
  · simp [h, le_refl]

theorem prefixSum_add_term_le {T : Nat} {f : Fin T → K} (hf : ∀ τ, 𝟎 ≤ᶠ f τ) (t : Fin T) :
    prefixSum t.val f +ᶠ f t ≤ᶠ finSum T f := by
  rw [← prefixSum_succ t f]
  unfold prefixSum
  exact finSum_ite_le (fun τ => τ.val < t.val + 1) hf

theorem term_lt_rem_of_total_lt {T : Nat} {f : Fin T → K} {B : K}
    (hf : ∀ τ, 𝟎 ≤ᶠ f τ) (hlt : finSum T f <ᶠ B) (t : Fin T) :
    f t <ᶠ B -ᶠ prefixSum t.val f := by
  have hle : prefixSum t.val f +ᶠ f t ≤ᶠ finSum T f := prefixSum_add_term_le hf t
  have hlt2 : prefixSum t.val f +ᶠ f t <ᶠ B := lt_of_le_of_lt hle hlt
  have h3 := add_lt_add_right hlt2 (negF (prefixSum t.val f))
  rw [add_comm (prefixSum t.val f) (f t), add_assoc, add_right_neg, add_zero] at h3
  exact h3

end FinSum

/-! ### Concrete Exact Rational Field `RatQ` -/

/-- Pre-rational pair `(num, den)` with positive denominator `0 < den`. -/
structure PreRat where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace PreRat

def equiv (a b : PreRat) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem equiv_refl (a : PreRat) : equiv a a := rfl
theorem equiv_symm {a b : PreRat} (h : equiv a b) : equiv b a := h.symm
theorem equiv_trans {a b c : PreRat} (h1 : equiv a b) (h2 : equiv b c) : equiv a c := by
  unfold equiv at *
  have hbd : (b.den : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  have hmul : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (c.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hbd hmul

instance : Setoid PreRat where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

def zero : PreRat := ⟨0, 1, Nat.zero_lt_one⟩
def one : PreRat := ⟨1, 1, Nat.zero_lt_one⟩

def add (a b : PreRat) : PreRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : PreRat) : PreRat := ⟨-a.num, a.den, a.den_pos⟩

def mul (a b : PreRat) : PreRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def inv (a : PreRat) : PreRat :=
  if h : a.num > 0 then
    ⟨(a.den : Int), a.num.toNat, by omega⟩
  else if h2 : a.num < 0 then
    ⟨-(a.den : Int), (-a.num).toNat, by omega⟩
  else
    zero

def le (a b : PreRat) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

theorem add_wd {a a' b b' : PreRat} (ha : a ≈ a') (hb : b ≈ b') : add a b ≈ add a' b' := by
  change (a.num * b.den + b.num * a.den) * (a'.den * b'.den : Nat) =
         (a'.num * b'.den + b'.num * a'.den) * (a.den * b.den : Nat)
  have ha' : a.num * (a'.den : Int) = a'.num * (a.den : Int) := ha
  have hb' : b.num * (b'.den : Int) = b'.num * (b.den : Int) := hb
  simp only [Int.natCast_mul, Int.add_mul]
  have t1 : (a.num * (b.den : Int)) * ((a'.den : Int) * (b'.den : Int)) =
            (a'.num * (b'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    calc (a.num * (b.den : Int)) * ((a'.den : Int) * (b'.den : Int))
        = (a.num * (a'.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by
            rw [Int.mul_assoc, ← Int.mul_assoc (b.den : Int), Int.mul_comm (b.den : Int) (a'.den : Int),
                Int.mul_assoc (a'.den : Int), ← Int.mul_assoc]
      _ = (a'.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by rw [ha']
      _ = (a'.num * (b'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (b'.den : Int),
                ← Int.mul_assoc (a.den : Int), Int.mul_comm (a.den : Int) (b'.den : Int),
                Int.mul_assoc (b'.den : Int), ← Int.mul_assoc]
  have t2 : (b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int)) =
            (b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    calc (b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int))
        = (b.num * (b'.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (a'.den : Int) (b'.den : Int),
                ← Int.mul_assoc (a.den : Int), Int.mul_comm (a.den : Int) (b'.den : Int),
                Int.mul_assoc (b'.den : Int), ← Int.mul_assoc]
      _ = (b'.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by rw [hb']
      _ = (b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (a'.den : Int),
                ← Int.mul_assoc (b.den : Int), Int.mul_comm (b.den : Int) (a'.den : Int),
                Int.mul_assoc (a'.den : Int), ← Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int)]
  rw [t1, t2]

theorem neg_wd {a a' : PreRat} (ha : a ≈ a') : neg a ≈ neg a' := by
  change (-a.num) * (a'.den : Int) = (-a'.num) * (a.den : Int)
  have ha' : a.num * (a'.den : Int) = a'.num * (a.den : Int) := ha
  rw [Int.neg_mul, Int.neg_mul, ha']

theorem mul_wd {a a' b b' : PreRat} (ha : a ≈ a') (hb : b ≈ b') : mul a b ≈ mul a' b' := by
  change (a.num * b.num) * (a'.den * b'.den : Nat) = (a'.num * b'.num) * (a.den * b.den : Nat)
  have ha' : a.num * (a'.den : Int) = a'.num * (a.den : Int) := ha
  have hb' : b.num * (b'.den : Int) = b'.num * (b.den : Int) := hb
  simp only [Int.natCast_mul]
  calc (a.num * b.num) * ((a'.den : Int) * (b'.den : Int))
      = (a.num * (a'.den : Int)) * (b.num * (b'.den : Int)) := by
          rw [Int.mul_assoc, ← Int.mul_assoc b.num, Int.mul_comm b.num (a'.den : Int),
              Int.mul_assoc (a'.den : Int), ← Int.mul_assoc]
    _ = (a'.num * (a.den : Int)) * (b'.num * (b.den : Int)) := by rw [ha', hb']
    _ = (a'.num * b'.num) * ((a.den : Int) * (b.den : Int)) := by
          rw [Int.mul_assoc, ← Int.mul_assoc (a.den : Int), Int.mul_comm (a.den : Int) b'.num,
              Int.mul_assoc b'.num, ← Int.mul_assoc]

theorem inv_wd {a b : PreRat} (hab : a ≈ b) : inv a ≈ inv b := by
  have h : a.num * (b.den : Int) = b.num * (a.den : Int) := hab
  have had : (0 : Int) < (a.den : Int) := Int.natCast_pos.mpr a.den_pos
  have hbd : (0 : Int) < (b.den : Int) := Int.natCast_pos.mpr b.den_pos
  unfold inv
  by_cases ha : a.num > 0
  · have hb : b.num > 0 := by
      have hp : 0 < a.num * (b.den : Int) := Int.mul_pos ha hbd
      rw [h] at hp
      exact Classical.byContradiction fun hle => by
        have hle' : b.num ≤ 0 := by omega
        have hnp : b.num * (a.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle' (Int.le_of_lt had)
        omega
    simp only [ha, hb, ↓reduceDIte]
    change (a.den : Int) * (b.num.toNat : Int) = (b.den : Int) * (a.num.toNat : Int)
    have hna : (a.num.toNat : Int) = a.num := Int.toNat_of_nonneg (Int.le_of_lt ha)
    have hnb : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hb)
    rw [hna, hnb, Int.mul_comm (a.den : Int), Int.mul_comm (b.den : Int), h]
  · by_cases ha2 : a.num < 0
    · have hb1 : ¬ (b.num > 0) := by
        intro hbp
        have hp : 0 < b.num * (a.den : Int) := Int.mul_pos hbp had
        rw [← h] at hp
        have hn : a.num * (b.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt ha2) (Int.le_of_lt hbd)
        omega
      have hb2 : b.num < 0 := by
        have hn : a.num * (b.den : Int) < 0 := Int.mul_neg_of_neg_of_pos ha2 hbd
        rw [h] at hn
        exact Classical.byContradiction fun hge => by
          have hge' : 0 ≤ b.num := by omega
          have hnn : 0 ≤ b.num * (a.den : Int) := Int.mul_nonneg hge' (Int.le_of_lt had)
          omega
      simp only [ha, ha2, hb1, hb2, ↓reduceDIte]
      change (-(a.den : Int)) * ((-b.num).toNat : Int) = (-(b.den : Int)) * ((-a.num).toNat : Int)
      have hna : ((-a.num).toNat : Int) = -a.num := Int.toNat_of_nonneg (by omega)
      have hnb : ((-b.num).toNat : Int) = -b.num := Int.toNat_of_nonneg (by omega)
      rw [hna, hnb, Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_comm (a.den : Int), Int.mul_comm (b.den : Int), h]
    · have haz : a.num = 0 := by omega
      have hbz : b.num = 0 := by
        rw [haz, Int.zero_mul] at h
        have h0 : b.num * (a.den : Int) = 0 * (a.den : Int) := by rw [Int.zero_mul]; exact h.symm
        exact Int.eq_of_mul_eq_mul_right (Int.natCast_ne_zero.mpr (Nat.ne_of_gt a.den_pos)) h0
      simp [haz, hbz]
      exact equiv_refl _

theorem le_wd_imp {a a' b b' : PreRat} (ha : a ≈ a') (hb : b ≈ b') (hle : le a b) : le a' b' := by
  have ha' : a.num * (a'.den : Int) = a'.num * (a.den : Int) := ha
  have hb' : b.num * (b'.den : Int) = b'.num * (b.den : Int) := hb
  have had : (0 : Int) < (a.den : Int) := Int.natCast_pos.mpr a.den_pos
  have hbd : (0 : Int) < (b.den : Int) := Int.natCast_pos.mpr b.den_pos
  have ha'd : (0 : Int) < (a'.den : Int) := Int.natCast_pos.mpr a'.den_pos
  have hb'd : (0 : Int) < (b'.den : Int) := Int.natCast_pos.mpr b'.den_pos
  have hpos1 : (0 : Int) < (a'.den : Int) * (b'.den : Int) := Int.mul_pos ha'd hb'd
  have hpos2 : (0 : Int) < (a.den : Int) * (b.den : Int) := Int.mul_pos had hbd
  have hmul : (a.num * (b.den : Int)) * ((a'.den : Int) * (b'.den : Int)) ≤
              (b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hpos1)
  have hl : (a.num * (b.den : Int)) * ((a'.den : Int) * (b'.den : Int)) =
            (a'.num * (b'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    calc (a.num * (b.den : Int)) * ((a'.den : Int) * (b'.den : Int))
        = (a.num * (a'.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by
            rw [Int.mul_assoc, ← Int.mul_assoc (b.den : Int), Int.mul_comm (b.den : Int) (a'.den : Int),
                Int.mul_assoc (a'.den : Int), ← Int.mul_assoc]
      _ = (a'.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by rw [ha']
      _ = (a'.num * (b'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (b'.den : Int),
                ← Int.mul_assoc (a.den : Int), Int.mul_comm (a.den : Int) (b'.den : Int),
                Int.mul_assoc (b'.den : Int), ← Int.mul_assoc]
  have hr : (b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int)) =
            (b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    calc (b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int))
        = (b.num * (b'.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (a'.den : Int) (b'.den : Int),
                ← Int.mul_assoc (a.den : Int), Int.mul_comm (a.den : Int) (b'.den : Int),
                Int.mul_assoc (b'.den : Int), ← Int.mul_assoc]
      _ = (b'.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by rw [hb']
      _ = (b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (a'.den : Int),
                ← Int.mul_assoc (b.den : Int), Int.mul_comm (b.den : Int) (a'.den : Int),
                Int.mul_assoc (a'.den : Int), ← Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int)]
  rw [hl, hr] at hmul
  exact Int.le_of_mul_le_mul_right hmul hpos2

theorem le_wd {a a' b b' : PreRat} (ha : a ≈ a') (hb : b ≈ b') : le a b = le a' b' :=
  propext ⟨le_wd_imp ha hb, le_wd_imp (equiv_symm ha) (equiv_symm hb)⟩

end PreRat

/-- Exact rational numbers constructed purely as a `Quotient` over `PreRat`. -/
def RatQ : Type := Quotient (inferInstance : Setoid PreRat)

namespace RatQ

def mk (n : Int) (d : Nat) (hd : 0 < d) : RatQ := Quotient.mk _ ⟨n, d, hd⟩
def zero : RatQ := Quotient.mk _ PreRat.zero
def one : RatQ := Quotient.mk _ PreRat.one

def add : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk _ (PreRat.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (PreRat.add_wd ha hb))

def neg : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk _ (PreRat.neg a))
    (fun _ _ ha => Quotient.sound (PreRat.neg_wd ha))

def mul : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk _ (PreRat.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (PreRat.mul_wd ha hb))

def inv : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk _ (PreRat.inv a))
    (fun _ _ ha => Quotient.sound (PreRat.inv_wd ha))

def le : RatQ → RatQ → Prop :=
  Quotient.lift₂ PreRat.le (fun _ _ _ _ ha hb => PreRat.le_wd ha hb)

def lt (a b : RatQ) : Prop := le a b ∧ ¬ le b a

instance : LinOrderedField RatQ where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  inv := inv
  le := le
  lt := lt
  add_assoc := fun a b c => by
    refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
    change ((x.num * y.den + y.num * x.den) * z.den + z.num * (x.den * y.den : Nat)) *
             (x.den * (y.den * z.den) : Nat) =
           (x.num * (y.den * z.den : Nat) + (y.num * z.den + z.num * y.den) * x.den) *
             ((x.den * y.den) * z.den : Nat)
    simp only [Int.natCast_mul, Int.add_mul]
    have hl : (x.num * (y.den : Int)) * (z.den : Int) = x.num * ((y.den : Int) * (z.den : Int)) :=
      Int.mul_assoc _ _ _
    have hm : (y.num * (x.den : Int)) * (z.den : Int) = (y.num * (z.den : Int)) * (x.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (x.den : Int), ← Int.mul_assoc]
    have hr : z.num * ((x.den : Int) * (y.den : Int)) = (z.num * (y.den : Int)) * (x.den : Int) := by
      rw [Int.mul_comm (x.den : Int), ← Int.mul_assoc]
    have hd : (x.den : Int) * ((y.den : Int) * (z.den : Int)) =
              ((x.den : Int) * (y.den : Int)) * (z.den : Int) := (Int.mul_assoc _ _ _).symm
    rw [hl, hm, hr, hd, Int.add_assoc]
  zero_add := fun a => by
    refine Quotient.inductionOn a fun x => Quotient.sound ?_
    change (0 * x.den + x.num * (1 : Nat)) * x.den = x.num * (1 * x.den : Nat)
    simp
  add_comm := fun a b => by
    refine Quotient.inductionOn₂ a b fun x y => Quotient.sound ?_
    change (x.num * y.den + y.num * x.den) * (y.den * x.den : Nat) =
           (y.num * x.den + x.num * y.den) * (x.den * y.den : Nat)
    rw [Int.add_comm (x.num * y.den), Nat.mul_comm y.den x.den]
  add_left_neg := fun a => by
    refine Quotient.inductionOn a fun x => Quotient.sound ?_
    change ((-x.num) * x.den + x.num * x.den) * (1 : Nat) = 0 * (x.den * x.den : Nat)
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc := fun a b c => by
    refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
    change ((x.num * y.num) * z.num) * (x.den * (y.den * z.den) : Nat) =
           (x.num * (y.num * z.num)) * ((x.den * y.den) * z.den : Nat)
    rw [Int.mul_assoc x.num y.num z.num, Nat.mul_assoc x.den y.den z.den]
  one_mul := fun a => by
    refine Quotient.inductionOn a fun x => Quotient.sound ?_
    change (1 * x.num) * x.den = x.num * (1 * x.den : Nat)
    simp
  mul_comm := fun a b => by
    refine Quotient.inductionOn₂ a b fun x y => Quotient.sound ?_
    change (x.num * y.num) * (y.den * x.den : Nat) = (y.num * x.num) * (x.den * y.den : Nat)
    rw [Int.mul_comm x.num y.num, Nat.mul_comm y.den x.den]
  left_distrib := fun a b c => by
    refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
    change (x.num * (y.num * z.den + z.num * y.den)) * ((x.den * y.den) * (x.den * z.den) : Nat) =
           ((x.num * y.num) * (x.den * z.den : Nat) + (x.num * z.num) * (x.den * y.den : Nat)) *
             (x.den * (y.den * z.den) : Nat)
    simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
    have t1 : (x.num * (y.num * (z.den : Int))) * (((x.den : Int) * (y.den : Int)) * ((x.den : Int) * (z.den : Int))) =
              ((x.num * y.num) * ((x.den : Int) * (z.den : Int))) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
      have c1 : (x.num * (y.num * (z.den : Int))) = (x.num * y.num) * (z.den : Int) := (Int.mul_assoc _ _ _).symm
      rw [c1]
      have c2 : ((x.num * y.num) * (z.den : Int)) * (((x.den : Int) * (y.den : Int)) * ((x.den : Int) * (z.den : Int))) =
                (x.num * y.num) * ((z.den : Int) * (((x.den : Int) * (y.den : Int)) * ((x.den : Int) * (z.den : Int)))) :=
        Int.mul_assoc _ _ _
      have c3 : ((x.num * y.num) * ((x.den : Int) * (z.den : Int))) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) =
                (x.num * y.num) * (((x.den : Int) * (z.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int)))) :=
        Int.mul_assoc _ _ _
      rw [c2, c3]
      apply congrArg (Int.mul (x.num * y.num))
      calc (z.den : Int) * (((x.den : Int) * (y.den : Int)) * ((x.den : Int) * (z.den : Int)))
          = ((x.den : Int) * (z.den : Int)) * ((z.den : Int) * ((x.den : Int) * (y.den : Int))) := by
              rw [Int.mul_comm ((x.den : Int) * (y.den : Int)), ← Int.mul_assoc,
                  Int.mul_comm (z.den : Int) ((x.den : Int) * (z.den : Int)), Int.mul_assoc]
        _ = ((x.den : Int) * (z.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
              apply congrArg (Int.mul ((x.den : Int) * (z.den : Int)))
              rw [Int.mul_comm (z.den : Int), Int.mul_assoc]
    have t2 : (x.num * (z.num * (y.den : Int))) * (((x.den : Int) * (y.den : Int)) * ((x.den : Int) * (z.den : Int))) =
              ((x.num * z.num) * ((x.den : Int) * (y.den : Int))) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
      have c1 : (x.num * (z.num * (y.den : Int))) = (x.num * z.num) * (y.den : Int) := (Int.mul_assoc _ _ _).symm
      rw [c1]
      have c2 : ((x.num * z.num) * (y.den : Int)) * (((x.den : Int) * (y.den : Int)) * ((x.den : Int) * (z.den : Int))) =
                (x.num * z.num) * ((y.den : Int) * (((x.den : Int) * (y.den : Int)) * ((x.den : Int) * (z.den : Int)))) :=
        Int.mul_assoc _ _ _
      have c3 : ((x.num * z.num) * ((x.den : Int) * (y.den : Int))) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) =
                (x.num * z.num) * (((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int)))) :=
        Int.mul_assoc _ _ _
      rw [c2, c3]
      apply congrArg (Int.mul (x.num * z.num))
      calc (y.den : Int) * (((x.den : Int) * (y.den : Int)) * ((x.den : Int) * (z.den : Int)))
          = ((x.den : Int) * (y.den : Int)) * ((y.den : Int) * ((x.den : Int) * (z.den : Int))) := by
              rw [← Int.mul_assoc, Int.mul_comm (y.den : Int), Int.mul_assoc]
        _ = ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
              apply congrArg (Int.mul ((x.den : Int) * (y.den : Int)))
              rw [← Int.mul_assoc, Int.mul_comm (y.den : Int) (x.den : Int), Int.mul_assoc]
    rw [t1, t2]
  zero_ne_one := fun h => by
    have h1 : PreRat.zero ≈ PreRat.one := Quotient.exact h
    change (0 : Int) * (1 : Nat) = (1 : Int) * (1 : Nat) at h1
    omega
  mul_inv_cancel := fun {a} hne => by
    refine Quotient.inductionOn a (fun x hne => ?_) hne
    apply Quotient.sound
    have hnz : x.num ≠ 0 := by
      intro hz
      apply hne
      apply Quotient.sound
      change x.num * (1 : Nat) = (0 : Int) * x.den
      simp [hz]
    unfold PreRat.inv
    by_cases hpos : x.num > 0
    · simp only [hpos, ↓reduceDIte]
      change (x.num * (x.den : Int)) * (1 : Nat) = (1 : Int) * (x.den * x.num.toNat : Nat)
      have hn : (x.num.toNat : Int) = x.num := Int.toNat_of_nonneg (Int.le_of_lt hpos)
      simp only [Int.natCast_mul, Int.natCast_one, hn]
      rw [Int.one_mul, Int.mul_one, Int.mul_comm]
    · have hneg : x.num < 0 := by omega
      simp only [hpos, hneg, ↓reduceDIte]
      change (x.num * (-(x.den : Int))) * (1 : Nat) = (1 : Int) * (x.den * (-x.num).toNat : Nat)
      have hn : ((-x.num).toNat : Int) = -x.num := Int.toNat_of_nonneg (by omega)
      simp only [Int.natCast_mul, Int.natCast_one, hn]
      rw [Int.one_mul, Int.mul_one, Int.mul_neg, Int.mul_neg, Int.mul_comm]
  inv_zero := Quotient.sound (by
    unfold PreRat.inv
    change PreRat.zero ≈ PreRat.zero
    exact PreRat.equiv_refl _)
  le_refl := fun a => Quotient.inductionOn a fun x => Int.le_refl _
  le_trans := fun {a b c} h1 h2 => by
    refine Quotient.inductionOn₃ a b c (fun x y z h1 h2 => ?_) h1 h2
    change x.num * (y.den : Int) ≤ y.num * (x.den : Int) at h1
    change y.num * (z.den : Int) ≤ z.num * (y.den : Int) at h2
    change x.num * (z.den : Int) ≤ z.num * (x.den : Int)
    have hyd : (0 : Int) < (y.den : Int) := Int.natCast_pos.mpr y.den_pos
    have hxd : (0 : Int) ≤ (x.den : Int) := Int.natCast_nonneg x.den
    have hzd : (0 : Int) ≤ (z.den : Int) := Int.natCast_nonneg z.den
    have m1 : (x.num * (y.den : Int)) * (z.den : Int) ≤ (y.num * (x.den : Int)) * (z.den : Int) :=
      Int.mul_le_mul_of_nonneg_right h1 hzd
    have m2 : (y.num * (z.den : Int)) * (x.den : Int) ≤ (z.num * (y.den : Int)) * (x.den : Int) :=
      Int.mul_le_mul_of_nonneg_right h2 hxd
    have e1 : (y.num * (x.den : Int)) * (z.den : Int) = (y.num * (z.den : Int)) * (x.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (x.den : Int), ← Int.mul_assoc]
    have e2 : (x.num * (y.den : Int)) * (z.den : Int) = (x.num * (z.den : Int)) * (y.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (y.den : Int), ← Int.mul_assoc]
    have e3 : (z.num * (y.den : Int)) * (x.den : Int) = (z.num * (x.den : Int)) * (y.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (y.den : Int), ← Int.mul_assoc]
    have m3 := Int.le_trans m1 (e1 ▸ m2)
    rw [e2, e3] at m3
    exact Int.le_of_mul_le_mul_right m3 hyd
  le_antisymm := fun {a b} h1 h2 => by
    refine Quotient.inductionOn₂ a b (fun x y h1 h2 => ?_) h1 h2
    exact Quotient.sound (Int.le_antisymm h1 h2)
  le_total := fun a b => by
    refine Quotient.inductionOn₂ a b fun x y => Int.le_total _ _
  lt_iff_le_not_le := fun _ _ => Iff.rfl
  add_le_add_left := fun {a b} h c => by
    refine Quotient.inductionOn₃ a b c (fun x y z h => ?_) h
    change x.num * (y.den : Int) ≤ y.num * (x.den : Int) at h
    change (z.num * (x.den : Int) + x.num * (z.den : Int)) * ((z.den * y.den : Nat) : Int) ≤
           (z.num * (y.den : Int) + y.num * (z.den : Int)) * ((z.den * x.den : Nat) : Int)
    simp only [Int.natCast_mul, Int.add_mul]
    have e1 : (z.num * (x.den : Int)) * ((z.den : Int) * (y.den : Int)) =
              (z.num * (y.den : Int)) * ((z.den : Int) * (x.den : Int)) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (x.den : Int), Int.mul_comm (x.den : Int) (z.den : Int),
          Int.mul_assoc (z.den : Int), Int.mul_comm (x.den : Int) (y.den : Int),
          ← Int.mul_assoc (z.den : Int), Int.mul_comm (z.den : Int) (y.den : Int),
          Int.mul_assoc (y.den : Int), ← Int.mul_assoc]
    have hpos : (0 : Int) ≤ (z.den : Int) * (z.den : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg z.den) (Int.natCast_nonneg z.den)
    have hmul := Int.mul_le_mul_of_nonneg_right h hpos
    have e2 : (x.num * (z.den : Int)) * ((z.den : Int) * (y.den : Int)) =
              (x.num * (y.den : Int)) * ((z.den : Int) * (z.den : Int)) := by
      rw [Int.mul_assoc, Int.mul_comm (z.den : Int) (y.den : Int),
          ← Int.mul_assoc (z.den : Int), Int.mul_comm (z.den : Int) (y.den : Int),
          Int.mul_assoc (y.den : Int), ← Int.mul_assoc]
    have e3 : (y.num * (z.den : Int)) * ((z.den : Int) * (x.den : Int)) =
              (y.num * (x.den : Int)) * ((z.den : Int) * (z.den : Int)) := by
      rw [Int.mul_assoc, Int.mul_comm (z.den : Int) (x.den : Int),
          ← Int.mul_assoc (z.den : Int), Int.mul_comm (z.den : Int) (x.den : Int),
          Int.mul_assoc (x.den : Int), ← Int.mul_assoc]
    rw [e1, e2, e3]
    exact Int.add_le_add_left hmul _
  mul_nonneg := fun {a b} ha hb => by
    refine Quotient.inductionOn₂ a b (fun x y ha hb => ?_) ha hb
    change (0 : Int) * (x.den : Int) ≤ x.num * (1 : Nat) at ha
    change (0 : Int) * (y.den : Int) ≤ y.num * (1 : Nat) at hb
    change (0 : Int) * ((x.den * y.den : Nat) : Int) ≤ (x.num * y.num) * (1 : Nat)
    simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at ha hb ⊢
    exact Int.mul_nonneg ha hb

theorem natCastK_eq (n : Nat) : (natCastK n : RatQ) = RatQ.mk (n : Int) 1 Nat.zero_lt_one := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change RatQ.add (natCastK k) RatQ.one = RatQ.mk ((k + 1 : Nat) : Int) 1 Nat.zero_lt_one
    rw [ih]
    apply Quotient.sound
    change ((k : Int) * (1 : Nat) + (1 : Int) * (1 : Nat)) * (1 : Nat) =
           ((k + 1 : Nat) : Int) * (1 * 1 : Nat)
    omega

/-- Archimedean property of `RatQ`: every positive rational exceeds `1 / N` for some `N ≥ 1`. -/
theorem archimedean_inv {ε : RatQ} (hε : (𝟎 : RatQ) <ᶠ ε) :
    ∃ N : Nat, 1 ≤ N ∧ (natCastK N : RatQ)⁻¹ᶠ <ᶠ ε := by
  refine Quotient.inductionOn ε (fun x hε => ?_) hε
  have hle : (0 : Int) * (x.den : Int) ≤ x.num * (1 : Nat) := hε.1
  have hnot : ¬ (x.num * (1 : Nat) ≤ (0 : Int) * (x.den : Int)) := hε.2
  simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at hle hnot
  have hxpos : 0 < x.num := by omega
  refine ⟨x.den + 1, by omega, ?_⟩
  rw [natCastK_eq (x.den + 1)]
  have hinv_eq : (RatQ.mk ((x.den + 1 : Nat) : Int) 1 Nat.zero_lt_one)⁻¹ᶠ =
      RatQ.mk 1 (x.den + 1) (Nat.succ_pos x.den) := by
    apply Quotient.sound
    unfold PreRat.inv
    have hgt : ((x.den + 1 : Nat) : Int) > 0 := by omega
    simp only [hgt, ↓reduceDIte]
    change (1 : Int) * ((x.den + 1 : Nat) : Int) = (1 : Int) * ((((x.den + 1 : Nat) : Int).toNat : Nat) : Int)
    omega
  change RatQ.lt ((RatQ.mk ((x.den + 1 : Nat) : Int) 1 Nat.zero_lt_one)⁻¹ᶠ) (Quotient.mk _ x)
  rw [hinv_eq]
  constructor
  · change (1 : Int) * (x.den : Int) ≤ x.num * ((x.den + 1 : Nat) : Int)
    have h1 : (1 : Int) ≤ x.num := by omega
    have h2 : (x.den : Int) ≤ ((x.den + 1 : Nat) : Int) := by omega
    have h3 : (1 : Int) * ((x.den + 1 : Nat) : Int) ≤ x.num * ((x.den + 1 : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_right h1 (by omega)
    omega
  · change ¬ (x.num * ((x.den + 1 : Nat) : Int) ≤ (1 : Int) * (x.den : Int))
    have h1 : (1 : Int) ≤ x.num := by omega
    have h3 : (1 : Int) * ((x.den + 1 : Nat) : Int) ≤ x.num * ((x.den + 1 : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_right h1 (by omega)
    omega

end RatQ

/-- Exported theorem (1 of 38; consistency witness): `RatQ` satisfies the `LinOrderedField` interface with `0 < 1`. -/
theorem ratq_ordered_field_witness : (𝟎 : RatQ) <ᶠ (𝟏 : RatQ) := zero_lt_one



section PowAndInt

variable {K : Type u} [LinOrderedField K]

def powK (a : K) : Nat → K
  | 0 => 𝟏
  | n + 1 => powK a n *ᶠ a

theorem powK_zero (a : K) : powK a 0 = 𝟏 := rfl
theorem powK_succ (a : K) (n : Nat) : powK a (n + 1) = powK a n *ᶠ a := rfl

theorem powK_pos {a : K} (ha : (𝟎 : K) <ᶠ a) : ∀ n : Nat, (𝟎 : K) <ᶠ powK a n
  | 0 => zero_lt_one
  | n + 1 => mul_pos (powK_pos ha n) ha

theorem powK_nonneg {a : K} (ha : (𝟎 : K) ≤ᶠ a) : ∀ n : Nat, (𝟎 : K) ≤ᶠ powK a n
  | 0 => zero_le_one
  | n + 1 => mul_nonneg (powK_nonneg ha n) ha

def intCastK : Int → K
  | Int.ofNat n => natCastK n
  | Int.negSucc n => negF (natCastK (n + 1))

theorem intCastK_zero : (intCastK 0 : K) = 𝟎 := rfl
theorem intCastK_one : (intCastK 1 : K) = 𝟏 := by
  show (𝟎 : K) +ᶠ 𝟏 = 𝟏
  exact zero_add 𝟏

theorem intCastK_neg_one : (intCastK (-1) : K) = negF 𝟏 := by
  show negF ((𝟎 : K) +ᶠ 𝟏) = negF 𝟏
  rw [zero_add]

theorem sq_nonneg (a : K) : (𝟎 : K) ≤ᶠ a *ᶠ a := by
  rcases le_total 𝟎 a with h | h
  · exact mul_nonneg h h
  · have hn : (𝟎 : K) ≤ᶠ negF a := by
      have h1 := add_le_add_right h (negF a)
      rw [add_right_neg, zero_add] at h1
      exact h1
    have hsq := mul_nonneg hn hn
    rw [neg_mul_neg] at hsq
    exact hsq

theorem le_of_mul_pos_left {a x y : K} (ha : (𝟎 : K) <ᶠ a) (h : a *ᶠ x ≤ᶠ a *ᶠ y) : x ≤ᶠ y := by
  have hi : (𝟎 : K) <ᶠ a⁻¹ᶠ := inv_pos ha
  have h1 := mul_le_mul_of_nonneg_left h (le_of_lt hi)
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel (ne_of_gt ha), one_mul, one_mul] at h1
  exact h1

theorem lt_of_mul_pos_left {a x y : K} (ha : (𝟎 : K) <ᶠ a) (h : a *ᶠ x <ᶠ a *ᶠ y) : x <ᶠ y := by
  have hi : (𝟎 : K) <ᶠ a⁻¹ᶠ := inv_pos ha
  have h1 := mul_lt_mul_of_pos_left h hi
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel (ne_of_gt ha), one_mul, one_mul] at h1
  exact h1

theorem pos_of_mul_pos_right {a b : K} (hb : (𝟎 : K) <ᶠ b) (hab : (𝟎 : K) <ᶠ a *ᶠ b) : (𝟎 : K) <ᶠ a := by
  rw [mul_comm] at hab
  have h0 : b *ᶠ (𝟎 : K) <ᶠ b *ᶠ a := by rw [mul_zero]; exact hab
  exact lt_of_mul_pos_left hb h0

theorem nonneg_of_mul_pos_left {a b : K} (ha : (𝟎 : K) <ᶠ a) (hab : (𝟎 : K) ≤ᶠ a *ᶠ b) : (𝟎 : K) ≤ᶠ b := by
  have h0 : a *ᶠ (𝟎 : K) ≤ᶠ a *ᶠ b := by rw [mul_zero]; exact hab
  exact le_of_mul_pos_left ha h0

theorem eq_zero_of_mul_self_eq_zero {a : K} (h : a *ᶠ a = 𝟎) : a = 𝟎 := by
  rcases le_total 𝟎 a with h0 | h0
  · rcases lt_or_eq_of_le h0 with hp | heq
    · exfalso; exact ne_of_gt (mul_pos hp hp) h
    · exact heq.symm
  · rcases lt_or_eq_of_le h0 with hn | heq
    · exfalso
      have hnp : (𝟎 : K) <ᶠ negF a := by
        have h1 := add_lt_add_right hn (negF a)
        rw [add_right_neg, zero_add] at h1
        exact h1
      have hpos : (𝟎 : K) <ᶠ (negF a) *ᶠ (negF a) := mul_pos hnp hnp
      rw [neg_mul_neg] at hpos
      exact ne_of_gt hpos h
    · exact heq

end PowAndInt

end MapkHopfCert
