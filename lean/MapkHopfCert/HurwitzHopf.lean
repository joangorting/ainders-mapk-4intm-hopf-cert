/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.

Exact degree-6 Hurwitz determinant factorization for purely imaginary root pairs,
absence of purely imaginary eigenvalues from H3 > 0, H4 > 0, and
(a6 > 0 -> H5 != 0), exact AM-GM flux-slice square soundness, and Positivstellensatz
strict positivity soundness over any linearly ordered field (while the purely algebraic
factorization identities hold over any commutative ring, this mechanization targets
linearly ordered fields).
-/
import MapkHopfCert.OrderedField

namespace MapkHopfCert

universe u

section HurwitzAlgebra

variable {K : Type u} [LinOrderedField K]

/-- Degree-6 Hurwitz determinants and cofactors matching
    p(z) = z^6 + a1*z^5 + a2*z^4 + a3*z^3 + a4*z^2 + a5*z + a6. -/
def hurwitzH1 (a1 : K) : K := a1

def hurwitzH2 (a1 a2 a3 : K) : K :=
  a1 *ᶠ a2 -ᶠ a3

def hurwitzH3 (a1 a2 a3 a4 a5 : K) : K :=
  a3 *ᶠ hurwitzH2 a1 a2 a3 -ᶠ a1 *ᶠ (a1 *ᶠ a4 -ᶠ a5)

def hurwitzM4 (a1 a2 a3 a4 a5 : K) : K :=
  a1 *ᶠ (a2 *ᶠ a2 -ᶠ a4) -ᶠ (a3 *ᶠ a2 -ᶠ a5)

def hurwitzH4 (a1 a2 a3 a4 a5 a6 : K) : K :=
  a4 *ᶠ hurwitzH3 a1 a2 a3 a4 a5 -ᶠ a5 *ᶠ hurwitzM4 a1 a2 a3 a4 a5 +ᶠ
    a6 *ᶠ (a1 *ᶠ hurwitzH2 a1 a2 a3)

def hurwitzK4 (a1 a2 a3 a4 a5 a6 : K) : K :=
  a3 *ᶠ hurwitzH3 a1 a2 a3 a4 a5 -ᶠ a5 *ᶠ (a1 *ᶠ hurwitzH2 a1 a2 a3) +ᶠ
    a6 *ᶠ (a1 *ᶠ a1 *ᶠ a1)

def hurwitzH5 (a1 a2 a3 a4 a5 a6 : K) : K :=
  a5 *ᶠ hurwitzH4 a1 a2 a3 a4 a5 a6 -ᶠ a6 *ᶠ hurwitzK4 a1 a2 a3 a4 a5 a6

/-- Algebraic condition for a monic degree-6 polynomial to have a purely imaginary
    root pair +-i*omega (with mu = omega^2 > 0):
    Re(p(i*omega)) = -mu^3 + a2*mu^2 - a4*mu + a6 = 0,
    Im(p(i*omega))/omega = a1*mu^2 - a3*mu + a5 = 0. -/
def HasPureImagRoot (a1 a2 a3 a4 a5 a6 : K) : Prop :=
  ∃ μ : K, (𝟎 <ᶠ μ) ∧
    ((negF (μ *ᶠ μ *ᶠ μ)) +ᶠ a2 *ᶠ (μ *ᶠ μ) -ᶠ a4 *ᶠ μ +ᶠ a6 = 𝟎) ∧
    (a1 *ᶠ (μ *ᶠ μ) -ᶠ a3 *ᶠ μ +ᶠ a5 = 𝟎)

private theorem add_sub_assoc_f (x y z : K) : x +ᶠ (y -ᶠ z) = (x +ᶠ y) -ᶠ z := by
  unfold fSub; rw [← add_assoc]

private theorem add_sub_cancel_mid (a b c : K) : (a +ᶠ b) -ᶠ (c +ᶠ b) = a -ᶠ c := by
  rw [sub_add_eq_sub_sub]
  unfold fSub
  rw [add_assoc a b (negF c), add_comm b (negF c), ← add_assoc a (negF c) b,
      add_assoc (a +ᶠ negF c) b (negF b), add_right_neg, add_zero]

private theorem add_sub_sub_cancel (x y z : K) : ((x -ᶠ y) -ᶠ (x -ᶠ z)) +ᶠ (y -ᶠ z) = 𝟎 := by
  unfold fSub
  rw [neg_add, neg_neg]
  have h1 : (x +ᶠ negF y) +ᶠ (negF x +ᶠ z) = negF y +ᶠ z := by
    calc (x +ᶠ negF y) +ᶠ (negF x +ᶠ z)
        = ((x +ᶠ negF y) +ᶠ negF x) +ᶠ z := (add_assoc _ _ _).symm
      _ = ((negF y +ᶠ x) +ᶠ negF x) +ᶠ z := by rw [add_comm x (negF y)]
      _ = (negF y +ᶠ (x +ᶠ negF x)) +ᶠ z := by rw [add_assoc (negF y) x (negF x)]
      _ = negF y +ᶠ z := by rw [add_right_neg, add_zero]
  rw [h1]
  calc (negF y +ᶠ z) +ᶠ (y +ᶠ negF z)
      = ((negF y +ᶠ z) +ᶠ y) +ᶠ negF z := (add_assoc _ _ _).symm
    _ = ((z +ᶠ negF y) +ᶠ y) +ᶠ negF z := by rw [add_comm (negF y) z]
    _ = (z +ᶠ (negF y +ᶠ y)) +ᶠ negF z := by rw [add_assoc z (negF y) y]
    _ = 𝟎 := by rw [add_left_neg, add_zero, add_right_neg]

private theorem factor_a5 {a1 a3 a5 μ : K}
    (hIm : a1 *ᶠ (μ *ᶠ μ) -ᶠ a3 *ᶠ μ +ᶠ a5 = 𝟎) :
    a5 = (a3 -ᶠ a1 *ᶠ μ) *ᶠ μ := by
  have h1 : a5 = a3 *ᶠ μ -ᶠ a1 *ᶠ (μ *ᶠ μ) := by
    have h2 := neg_eq_of_add_eq_zero hIm
    rw [← h2]
    unfold fSub
    rw [neg_add, neg_neg, add_comm]
  rw [h1, sub_mul, mul_assoc]

private theorem factor_a6 {a2 a4 a6 μ : K}
    (hRe : (negF (μ *ᶠ μ *ᶠ μ)) +ᶠ a2 *ᶠ (μ *ᶠ μ) -ᶠ a4 *ᶠ μ +ᶠ a6 = 𝟎) :
    a6 = (a4 -ᶠ a2 *ᶠ μ +ᶠ μ *ᶠ μ) *ᶠ μ := by
  have h1 : a6 = a4 *ᶠ μ -ᶠ a2 *ᶠ (μ *ᶠ μ) +ᶠ μ *ᶠ μ *ᶠ μ := by
    have h2 := neg_eq_of_add_eq_zero hRe
    rw [← h2]
    unfold fSub
    rw [neg_add, neg_neg, neg_add, neg_neg]
    rw [add_comm (μ *ᶠ μ *ᶠ μ) (negF (a2 *ᶠ (μ *ᶠ μ)))]
    rw [add_comm (negF (a2 *ᶠ (μ *ᶠ μ)) +ᶠ μ *ᶠ μ *ᶠ μ) (a4 *ᶠ μ)]
    rw [← add_assoc]
  rw [h1, right_distrib, sub_mul, mul_assoc a2 μ μ]

/-- Exact quotient Hurwitz determinants for q(z) = z^4 + b1*z^3 + b2*z^2 + b3*z + b4
    when p(z) = (z^2 + mu) * q(z). -/
theorem pure_imag_factor_H2 (b1 b2 b3 μ : K) :
    hurwitzH2 b1 (b2 +ᶠ μ) (b3 +ᶠ b1 *ᶠ μ) = b1 *ᶠ b2 -ᶠ b3 := by
  unfold hurwitzH2
  rw [left_distrib, add_sub_cancel_mid]

theorem pure_imag_factor_H3 (b1 b2 b3 b4 μ : K) :
    hurwitzH3 b1 (b2 +ᶠ μ) (b3 +ᶠ b1 *ᶠ μ) (b4 +ᶠ b2 *ᶠ μ) (b3 *ᶠ μ) =
      b3 *ᶠ (b1 *ᶠ b2 -ᶠ b3) -ᶠ (b1 *ᶠ b1) *ᶠ b4 := by
  unfold hurwitzH3
  rw [pure_imag_factor_H2]
  have hinner : b1 *ᶠ (b4 +ᶠ b2 *ᶠ μ) -ᶠ b3 *ᶠ μ =
      b1 *ᶠ b4 +ᶠ (b1 *ᶠ b2 -ᶠ b3) *ᶠ μ := by
    rw [left_distrib, sub_mul, mul_assoc, add_sub_assoc_f]
  rw [hinner, right_distrib, left_distrib]
  have hcancel : (b1 *ᶠ μ) *ᶠ (b1 *ᶠ b2 -ᶠ b3) = b1 *ᶠ ((b1 *ᶠ b2 -ᶠ b3) *ᶠ μ) := by
    rw [mul_assoc, mul_comm μ (b1 *ᶠ b2 -ᶠ b3)]
  rw [hcancel, add_sub_cancel_mid, mul_assoc]

theorem pure_imag_factor_M4 (b1 b2 b3 b4 μ : K) :
    hurwitzM4 b1 (b2 +ᶠ μ) (b3 +ᶠ b1 *ᶠ μ) (b4 +ᶠ b2 *ᶠ μ) (b3 *ᶠ μ) =
      b2 *ᶠ (b1 *ᶠ b2 -ᶠ b3) -ᶠ b1 *ᶠ b4 := by
  unfold hurwitzM4
  have h1 : (b2 +ᶠ μ) *ᶠ (b2 +ᶠ μ) -ᶠ (b4 +ᶠ b2 *ᶠ μ) =
      (b2 *ᶠ b2 -ᶠ b4) +ᶠ (b2 *ᶠ μ +ᶠ μ *ᶠ μ) := by
    rw [right_distrib, left_distrib, left_distrib, mul_comm μ b2]
    unfold fSub
    rw [neg_add]
    have hmid : ((b2 *ᶠ b2 +ᶠ b2 *ᶠ μ) +ᶠ (b2 *ᶠ μ +ᶠ μ *ᶠ μ)) +ᶠ (negF b4 +ᶠ negF (b2 *ᶠ μ)) =
        (b2 *ᶠ b2 +ᶠ negF b4) +ᶠ (b2 *ᶠ μ +ᶠ μ *ᶠ μ) := by
      calc ((b2 *ᶠ b2 +ᶠ b2 *ᶠ μ) +ᶠ (b2 *ᶠ μ +ᶠ μ *ᶠ μ)) +ᶠ (negF b4 +ᶠ negF (b2 *ᶠ μ))
          = (((b2 *ᶠ b2 +ᶠ b2 *ᶠ μ) +ᶠ (b2 *ᶠ μ +ᶠ μ *ᶠ μ)) +ᶠ negF (b2 *ᶠ μ)) +ᶠ negF b4 := by
              rw [add_comm (negF b4) (negF (b2 *ᶠ μ)), ← add_assoc]
        _ = (b2 *ᶠ b2 +ᶠ ((b2 *ᶠ μ +ᶠ (b2 *ᶠ μ +ᶠ μ *ᶠ μ)) +ᶠ negF (b2 *ᶠ μ))) +ᶠ negF b4 := by
              rw [add_assoc (b2 *ᶠ b2) (b2 *ᶠ μ) (b2 *ᶠ μ +ᶠ μ *ᶠ μ),
                  add_assoc (b2 *ᶠ b2) (b2 *ᶠ μ +ᶠ (b2 *ᶠ μ +ᶠ μ *ᶠ μ)) (negF (b2 *ᶠ μ))]
        _ = (b2 *ᶠ b2 +ᶠ (b2 *ᶠ μ +ᶠ μ *ᶠ μ)) +ᶠ negF b4 := by
              rw [add_comm (b2 *ᶠ μ) (b2 *ᶠ μ +ᶠ μ *ᶠ μ),
                  add_assoc (b2 *ᶠ μ +ᶠ μ *ᶠ μ) (b2 *ᶠ μ) (negF (b2 *ᶠ μ)),
                  add_right_neg, add_zero]
        _ = (b2 *ᶠ b2 +ᶠ negF b4) +ᶠ (b2 *ᶠ μ +ᶠ μ *ᶠ μ) := by
              rw [add_assoc (b2 *ᶠ b2), add_comm (b2 *ᶠ μ +ᶠ μ *ᶠ μ) (negF b4), ← add_assoc]
    exact hmid
  have h2 : (b3 +ᶠ b1 *ᶠ μ) *ᶠ (b2 +ᶠ μ) -ᶠ b3 *ᶠ μ =
      b3 *ᶠ b2 +ᶠ b1 *ᶠ (b2 *ᶠ μ +ᶠ μ *ᶠ μ) := by
    rw [right_distrib, left_distrib, left_distrib]
    have hm1 : (b1 *ᶠ μ) *ᶠ b2 = b1 *ᶠ (b2 *ᶠ μ) := by rw [mul_assoc, mul_comm μ b2]
    have hm2 : (b1 *ᶠ μ) *ᶠ μ = b1 *ᶠ (μ *ᶠ μ) := by rw [mul_assoc]
    rw [hm1, hm2, ← left_distrib b1 (b2 *ᶠ μ) (μ *ᶠ μ)]
    unfold fSub
    rw [add_assoc (b3 *ᶠ b2) (b3 *ᶠ μ),
        add_comm (b3 *ᶠ μ) (b1 *ᶠ (b2 *ᶠ μ +ᶠ μ *ᶠ μ)),
        ← add_assoc (b3 *ᶠ b2),
        add_assoc, add_right_neg, add_zero]
  rw [h1, h2, left_distrib, add_sub_cancel_mid]
  rw [mul_sub, mul_sub]
  have hm : b1 *ᶠ (b2 *ᶠ b2) = b2 *ᶠ (b1 *ᶠ b2) := by
    calc b1 *ᶠ (b2 *ᶠ b2) = (b1 *ᶠ b2) *ᶠ b2 := (mul_assoc b1 b2 b2).symm
      _ = b2 *ᶠ (b1 *ᶠ b2) := mul_comm (b1 *ᶠ b2) b2
  rw [hm, mul_comm b3 b2]
  unfold fSub
  rw [add_assoc, add_comm (negF (b1 *ᶠ b4)) (negF (b2 *ᶠ b3)), ← add_assoc]

/-- Core algebraic identity: whenever p(z) = (z^2 + mu) * q(z),
    det(H4(p)) = b4 * det(H3(p)) = b4 * det(H3(q)). -/
theorem pure_imag_factor_H4 (b1 b2 b3 b4 μ : K) :
    hurwitzH4 b1 (b2 +ᶠ μ) (b3 +ᶠ b1 *ᶠ μ) (b4 +ᶠ b2 *ᶠ μ) (b3 *ᶠ μ) (b4 *ᶠ μ) =
      b4 *ᶠ hurwitzH3 b1 (b2 +ᶠ μ) (b3 +ᶠ b1 *ᶠ μ) (b4 +ᶠ b2 *ᶠ μ) (b3 *ᶠ μ) := by
  unfold hurwitzH4
  rw [pure_imag_factor_H3, pure_imag_factor_M4, pure_imag_factor_H2]
  let H2q := b1 *ᶠ b2 -ᶠ b3
  let H3q := b3 *ᶠ H2q -ᶠ (b1 *ᶠ b1) *ᶠ b4
  change (b4 +ᶠ b2 *ᶠ μ) *ᶠ H3q -ᶠ (b3 *ᶠ μ) *ᶠ (b2 *ᶠ H2q -ᶠ b1 *ᶠ b4) +ᶠ
      (b4 *ᶠ μ) *ᶠ (b1 *ᶠ H2q) = b4 *ᶠ H3q
  rw [right_distrib b4 (b2 *ᶠ μ) H3q]
  have hzero : (b2 *ᶠ μ) *ᶠ H3q -ᶠ (b3 *ᶠ μ) *ᶠ (b2 *ᶠ H2q -ᶠ b1 *ᶠ b4) +ᶠ
      (b4 *ᶠ μ) *ᶠ (b1 *ᶠ H2q) = 𝟎 := by
    have hterm1 : (b2 *ᶠ μ) *ᶠ H3q = μ *ᶠ (b2 *ᶠ (b3 *ᶠ H2q) -ᶠ b2 *ᶠ ((b1 *ᶠ b1) *ᶠ b4)) := by
      change (b2 *ᶠ μ) *ᶠ (b3 *ᶠ H2q -ᶠ (b1 *ᶠ b1) *ᶠ b4) = _
      rw [mul_comm b2 μ, mul_assoc, mul_sub]
    have hterm2 : (b3 *ᶠ μ) *ᶠ (b2 *ᶠ H2q -ᶠ b1 *ᶠ b4) =
        μ *ᶠ (b2 *ᶠ (b3 *ᶠ H2q) -ᶠ b3 *ᶠ (b1 *ᶠ b4)) := by
      rw [mul_comm b3 μ, mul_assoc, mul_sub]
      congr 1; congr 1
      rw [← mul_assoc, mul_comm b3 b2, mul_assoc]
    have hterm3 : (b4 *ᶠ μ) *ᶠ (b1 *ᶠ H2q) =
        μ *ᶠ (b2 *ᶠ ((b1 *ᶠ b1) *ᶠ b4) -ᶠ b3 *ᶠ (b1 *ᶠ b4)) := by
      rw [mul_comm b4 μ, mul_assoc]
      congr 1
      have hH2 : b4 *ᶠ (b1 *ᶠ H2q) = (b1 *ᶠ b4) *ᶠ (b1 *ᶠ b2 -ᶠ b3) := by
        change b4 *ᶠ (b1 *ᶠ (b1 *ᶠ b2 -ᶠ b3)) = _
        rw [← mul_assoc, mul_comm b4 b1]
      rw [hH2, mul_sub]
      congr 1
      · calc (b1 *ᶠ b4) *ᶠ (b1 *ᶠ b2)
            = b2 *ᶠ (b1 *ᶠ (b1 *ᶠ b4)) := by
                rw [mul_comm (b1 *ᶠ b4) (b1 *ᶠ b2), mul_comm b1 b2, mul_assoc]
          _ = b2 *ᶠ ((b1 *ᶠ b1) *ᶠ b4) := by rw [← mul_assoc b1 b1 b4]
      · rw [mul_comm (b1 *ᶠ b4) b3]
    rw [hterm1, hterm2, hterm3, ← mul_sub, ← left_distrib, add_sub_sub_cancel, mul_zero]
  unfold fSub at hzero ⊢
  rw [add_assoc (b4 *ᶠ H3q) ((b2 *ᶠ μ) *ᶠ H3q) _,
      add_assoc (b4 *ᶠ H3q) (((b2 *ᶠ μ) *ᶠ H3q) +ᶠ _) _,
      hzero, add_zero]

/-- Core algebraic identity: whenever p(z) = (z^2 + mu) * q(z),
    K4(p) = b3 * det(H3(p)) = b3 * det(H3(q)). -/
theorem pure_imag_factor_K4 (b1 b2 b3 b4 μ : K) :
    hurwitzK4 b1 (b2 +ᶠ μ) (b3 +ᶠ b1 *ᶠ μ) (b4 +ᶠ b2 *ᶠ μ) (b3 *ᶠ μ) (b4 *ᶠ μ) =
      b3 *ᶠ hurwitzH3 b1 (b2 +ᶠ μ) (b3 +ᶠ b1 *ᶠ μ) (b4 +ᶠ b2 *ᶠ μ) (b3 *ᶠ μ) := by
  unfold hurwitzK4
  rw [pure_imag_factor_H3, pure_imag_factor_H2]
  let H2q := b1 *ᶠ b2 -ᶠ b3
  let H3q := b3 *ᶠ H2q -ᶠ (b1 *ᶠ b1) *ᶠ b4
  change (b3 +ᶠ b1 *ᶠ μ) *ᶠ H3q -ᶠ (b3 *ᶠ μ) *ᶠ (b1 *ᶠ H2q) +ᶠ
      (b4 *ᶠ μ) *ᶠ (b1 *ᶠ b1 *ᶠ b1) = b3 *ᶠ H3q
  rw [right_distrib b3 (b1 *ᶠ μ) H3q]
  have hzero : (b1 *ᶠ μ) *ᶠ H3q -ᶠ (b3 *ᶠ μ) *ᶠ (b1 *ᶠ H2q) +ᶠ (b4 *ᶠ μ) *ᶠ (b1 *ᶠ b1 *ᶠ b1) = 𝟎 := by
    have h1 : (b1 *ᶠ μ) *ᶠ H3q = (b1 *ᶠ μ) *ᶠ (b3 *ᶠ H2q) -ᶠ (b1 *ᶠ μ) *ᶠ ((b1 *ᶠ b1) *ᶠ b4) :=
      mul_sub _ _ _
    have h2 : (b3 *ᶠ μ) *ᶠ (b1 *ᶠ H2q) = (b1 *ᶠ μ) *ᶠ (b3 *ᶠ H2q) := by
      calc (b3 *ᶠ μ) *ᶠ (b1 *ᶠ H2q)
          = ((b3 *ᶠ μ) *ᶠ b1) *ᶠ H2q := (mul_assoc _ _ _).symm
        _ = ((b1 *ᶠ μ) *ᶠ b3) *ᶠ H2q := by
              congr 1
              calc (b3 *ᶠ μ) *ᶠ b1 = b3 *ᶠ (μ *ᶠ b1) := mul_assoc b3 μ b1
                _ = b3 *ᶠ (b1 *ᶠ μ) := by rw [mul_comm μ b1]
                _ = (b1 *ᶠ μ) *ᶠ b3 := mul_comm b3 (b1 *ᶠ μ)
        _ = (b1 *ᶠ μ) *ᶠ (b3 *ᶠ H2q) := mul_assoc _ _ _
    have h3 : (b4 *ᶠ μ) *ᶠ (b1 *ᶠ b1 *ᶠ b1) = (b1 *ᶠ μ) *ᶠ ((b1 *ᶠ b1) *ᶠ b4) := by
      calc (b4 *ᶠ μ) *ᶠ (b1 *ᶠ b1 *ᶠ b1)
          = (b1 *ᶠ b1) *ᶠ (b1 *ᶠ (b4 *ᶠ μ)) := by
              rw [mul_comm (b4 *ᶠ μ), mul_assoc]
        _ = (b1 *ᶠ b1) *ᶠ ((b1 *ᶠ μ) *ᶠ b4) := by
              congr 1; rw [mul_comm b4 μ, ← mul_assoc]
        _ = (b1 *ᶠ μ) *ᶠ ((b1 *ᶠ b1) *ᶠ b4) := by
              rw [mul_comm (b1 *ᶠ b1), mul_assoc, mul_comm b4 (b1 *ᶠ b1)]
    rw [h1, h2, h3]
    unfold fSub
    rw [add_assoc ((b1 *ᶠ μ) *ᶠ (b3 *ᶠ H2q)) (negF _) (negF _),
        add_comm (negF ((b1 *ᶠ μ) *ᶠ ((b1 *ᶠ b1) *ᶠ b4))) (negF ((b1 *ᶠ μ) *ᶠ (b3 *ᶠ H2q))),
        ← add_assoc, add_right_neg, zero_add, add_left_neg]
  unfold fSub at hzero ⊢
  rw [add_assoc (b3 *ᶠ H3q) ((b1 *ᶠ μ) *ᶠ H3q) _,
      add_assoc (b3 *ᶠ H3q) (((b1 *ᶠ μ) *ᶠ H3q) +ᶠ _) _,
      hzero, add_zero]

/-- Core algebraic identity: whenever p(z) = (z^2 + mu) * q(z), det(H5(p)) = 0 identically. -/
theorem pure_imag_factor_H5_zero (b1 b2 b3 b4 μ : K) :
    hurwitzH5 b1 (b2 +ᶠ μ) (b3 +ᶠ b1 *ᶠ μ) (b4 +ᶠ b2 *ᶠ μ) (b3 *ᶠ μ) (b4 *ᶠ μ) = 𝟎 := by
  unfold hurwitzH5
  rw [pure_imag_factor_H4, pure_imag_factor_K4]
  let H3p := hurwitzH3 b1 (b2 +ᶠ μ) (b3 +ᶠ b1 *ᶠ μ) (b4 +ᶠ b2 *ᶠ μ) (b3 *ᶠ μ)
  have heq : (b3 *ᶠ μ) *ᶠ (b4 *ᶠ H3p) = (b4 *ᶠ μ) *ᶠ (b3 *ᶠ H3p) := by
    calc (b3 *ᶠ μ) *ᶠ (b4 *ᶠ H3p)
        = (b3 *ᶠ (μ *ᶠ b4)) *ᶠ H3p := by rw [← mul_assoc, mul_assoc b3 μ b4]
      _ = (b3 *ᶠ (b4 *ᶠ μ)) *ᶠ H3p := by rw [mul_comm μ b4]
      _ = ((b4 *ᶠ μ) *ᶠ b3) *ᶠ H3p := by rw [mul_comm b3 (b4 *ᶠ μ)]
      _ = (b4 *ᶠ μ) *ᶠ (b3 *ᶠ H3p) := mul_assoc _ _ _
  exact by change (b3 *ᶠ μ) *ᶠ (b4 *ᶠ H3p) -ᶠ (b4 *ᶠ μ) *ᶠ (b3 *ᶠ H3p) = 𝟎; rw [heq, sub_self]

/-- Helper: reconstruct (a2, a3, a4, a5, a6) from (b1, b2, b3, b4, mu) given HasPureImagRoot. -/
private theorem pure_imag_reconstruct {a1 a2 a3 a4 a5 a6 μ : K}
    (hRe : (negF (μ *ᶠ μ *ᶠ μ)) +ᶠ a2 *ᶠ (μ *ᶠ μ) -ᶠ a4 *ᶠ μ +ᶠ a6 = 𝟎)
    (hIm : a1 *ᶠ (μ *ᶠ μ) -ᶠ a3 *ᶠ μ +ᶠ a5 = 𝟎) :
    let b1 := a1
    let b2 := a2 -ᶠ μ
    let b3 := a3 -ᶠ a1 *ᶠ μ
    let b4 := a4 -ᶠ a2 *ᶠ μ +ᶠ μ *ᶠ μ
    a2 = b2 +ᶠ μ ∧ a3 = b3 +ᶠ b1 *ᶠ μ ∧ a4 = b4 +ᶠ b2 *ᶠ μ ∧
    a5 = b3 *ᶠ μ ∧ a6 = b4 *ᶠ μ := by
  refine ⟨(sub_add_cancel a2 μ).symm, (sub_add_cancel a3 (a1 *ᶠ μ)).symm, ?_, factor_a5 hIm, factor_a6 hRe⟩
  change a4 = (a4 -ᶠ a2 *ᶠ μ +ᶠ μ *ᶠ μ) +ᶠ (a2 -ᶠ μ) *ᶠ μ
  rw [sub_mul]
  unfold fSub
  rw [add_assoc (a4 +ᶠ negF (a2 *ᶠ μ)) (μ *ᶠ μ) (a2 *ᶠ μ +ᶠ negF (μ *ᶠ μ)),
      add_comm (a2 *ᶠ μ) (negF (μ *ᶠ μ)),
      ← add_assoc (μ *ᶠ μ) (negF (μ *ᶠ μ)) (a2 *ᶠ μ),
      add_right_neg, zero_add, add_assoc, add_left_neg, add_zero]

/-- Theorem (Absence of Purely Imaginary Eigenvalues for Degree-6 Polynomials):
    If H3 > 0, H4 > 0, and (a6 > 0 -> H5 != 0), then p(z) has NO purely imaginary root pair
    +-i*omega (omega != 0) -- including at unstable steady states with a6 <= 0.
    This matches the exact det(H5) != 0 hypothesis of Feliu-Kaihnsa Proposition 2.1 for s = 6. -/
theorem no_pure_imag_root_of_hurwitz {a1 a2 a3 a4 a5 a6 : K}
    (hH3 : 𝟎 <ᶠ hurwitzH3 a1 a2 a3 a4 a5)
    (hH4 : 𝟎 <ᶠ hurwitzH4 a1 a2 a3 a4 a5 a6)
    (hH5 : (𝟎 <ᶠ a6) → hurwitzH5 a1 a2 a3 a4 a5 a6 ≠ 𝟎) :
    ¬ HasPureImagRoot a1 a2 a3 a4 a5 a6 := by
  intro ⟨μ, hμ, hRe, hIm⟩
  rcases pure_imag_reconstruct hRe hIm with ⟨ha2, ha3, ha4, ha5, ha6⟩
  let b1 := a1
  let b2 := a2 -ᶠ μ
  let b3 := a3 -ᶠ a1 *ᶠ μ
  let b4 := a4 -ᶠ a2 *ᶠ μ +ᶠ μ *ᶠ μ
  have hH4_fac : hurwitzH4 a1 a2 a3 a4 a5 a6 = b4 *ᶠ hurwitzH3 a1 a2 a3 a4 a5 := by
    calc hurwitzH4 a1 a2 a3 a4 a5 a6
        = hurwitzH4 b1 (b2 +ᶠ μ) (b3 +ᶠ b1 *ᶠ μ) (b4 +ᶠ b2 *ᶠ μ) (b3 *ᶠ μ) (b4 *ᶠ μ) := by
            rw [← ha2, ← ha3, ← ha4, ← ha5, ← ha6]
      _ = b4 *ᶠ hurwitzH3 b1 (b2 +ᶠ μ) (b3 +ᶠ b1 *ᶠ μ) (b4 +ᶠ b2 *ᶠ μ) (b3 *ᶠ μ) :=
            pure_imag_factor_H4 b1 b2 b3 b4 μ
      _ = b4 *ᶠ hurwitzH3 a1 a2 a3 a4 a5 := by
            rw [← ha2, ← ha3, ← ha4, ← ha5]
  have hb4_pos : 𝟎 <ᶠ b4 := by
    rw [hH4_fac] at hH4
    exact pos_of_mul_pos_right hH3 hH4
  have ha6_pos : 𝟎 <ᶠ a6 := by
    rw [ha6]
    exact mul_pos hb4_pos hμ
  have hH5_ne : hurwitzH5 a1 a2 a3 a4 a5 a6 ≠ 𝟎 := hH5 ha6_pos
  have hH5_zero : hurwitzH5 a1 a2 a3 a4 a5 a6 = 𝟎 := by
    calc hurwitzH5 a1 a2 a3 a4 a5 a6
        = hurwitzH5 b1 (b2 +ᶠ μ) (b3 +ᶠ b1 *ᶠ μ) (b4 +ᶠ b2 *ᶠ μ) (b3 *ᶠ μ) (b4 *ᶠ μ) := by
            rw [← ha2, ← ha3, ← ha4, ← ha5, ← ha6]
      _ = 𝟎 := pure_imag_factor_H5_zero b1 b2 b3 b4 μ
  exact hH5_ne hH5_zero

/-- Zero-Hopf exclusion: whenever a6 = 0 and H5 != 0, no purely imaginary root pair exists. -/
theorem no_zero_hopf_of_hurwitz {a1 a2 a3 a4 a5 : K}
    (hH5 : hurwitzH5 a1 a2 a3 a4 a5 𝟎 ≠ 𝟎) :
    ¬ HasPureImagRoot a1 a2 a3 a4 a5 𝟎 := by
  intro ⟨μ, _, hRe, hIm⟩
  rcases pure_imag_reconstruct hRe hIm with ⟨ha2, ha3, ha4, ha5, ha6⟩
  let b1 := a1
  let b2 := a2 -ᶠ μ
  let b3 := a3 -ᶠ a1 *ᶠ μ
  let b4 := a4 -ᶠ a2 *ᶠ μ +ᶠ μ *ᶠ μ
  have hH5_zero : hurwitzH5 a1 a2 a3 a4 a5 𝟎 = 𝟎 := by
    calc hurwitzH5 a1 a2 a3 a4 a5 𝟎
        = hurwitzH5 b1 (b2 +ᶠ μ) (b3 +ᶠ b1 *ᶠ μ) (b4 +ᶠ b2 *ᶠ μ) (b3 *ᶠ μ) (b4 *ᶠ μ) := by
            rw [← ha2, ← ha3, ← ha4, ← ha5, ← ha6]
      _ = 𝟎 := pure_imag_factor_H5_zero b1 b2 b3 b4 μ
  exact hH5 hH5_zero

/-- Exact AM-GM quadratic form lemma over any linearly ordered field (no square roots required):
    if a > 0 and c^2 <= 4*a*b, then a*x^2 - c*x*y + b*y^2 >= 0 for all x, y in K. -/
theorem amgm_square_nonneg {a b c x y : K}
    (ha : 𝟎 <ᶠ a)
    (hdisc : c *ᶠ c ≤ᶠ natCastK 4 *ᶠ a *ᶠ b) :
    𝟎 ≤ᶠ a *ᶠ (x *ᶠ x) -ᶠ c *ᶠ (x *ᶠ y) +ᶠ b *ᶠ (y *ᶠ y) := by
  have h4pos : (𝟎 : K) <ᶠ natCastK 4 := natCastK_pos (by decide)
  have h4a_pos : 𝟎 <ᶠ natCastK 4 *ᶠ a := mul_pos h4pos ha
  have h4eq : (natCastK 4 : K) = natCastK 2 *ᶠ natCastK 2 := natCastK_mul 2 2
  have h2eq : (natCastK 2 : K) = 𝟏 +ᶠ 𝟏 := by
    show (𝟎 +ᶠ 𝟏) +ᶠ 𝟏 = 𝟏 +ᶠ 𝟏
    rw [zero_add]
  have hident : (natCastK 4 *ᶠ a) *ᶠ (a *ᶠ (x *ᶠ x) -ᶠ c *ᶠ (x *ᶠ y) +ᶠ b *ᶠ (y *ᶠ y)) =
      ((natCastK 2 *ᶠ a *ᶠ x) -ᶠ (c *ᶠ y)) *ᶠ ((natCastK 2 *ᶠ a *ᶠ x) -ᶠ (c *ᶠ y)) +ᶠ
      (natCastK 4 *ᶠ a *ᶠ b -ᶠ c *ᶠ c) *ᶠ (y *ᶠ y) := by
    let u := natCastK 2 *ᶠ a *ᶠ x
    let v := c *ᶠ y
    have hsq_exp : (u -ᶠ v) *ᶠ (u -ᶠ v) = u *ᶠ u -ᶠ (natCastK 2 *ᶠ (u *ᶠ v)) +ᶠ v *ᶠ v := by
      rw [sub_mul, mul_sub, mul_sub, mul_comm v u, h2eq, right_distrib, one_mul]
      unfold fSub
      rw [neg_add, neg_add, neg_neg]
      rw [← add_assoc (u *ᶠ u) (negF (u *ᶠ v)) (negF (u *ᶠ v)),
          ← add_assoc (u *ᶠ u +ᶠ negF (u *ᶠ v)) (negF (u *ᶠ v)) (v *ᶠ v)]
    have huu : u *ᶠ u = (natCastK 4 *ᶠ a) *ᶠ (a *ᶠ (x *ᶠ x)) := by
      change (natCastK 2 *ᶠ a *ᶠ x) *ᶠ (natCastK 2 *ᶠ a *ᶠ x) = (natCastK 4 *ᶠ a) *ᶠ (a *ᶠ (x *ᶠ x))
      rw [h4eq]
      calc (natCastK 2 *ᶠ a *ᶠ x) *ᶠ (natCastK 2 *ᶠ a *ᶠ x)
          = ((natCastK 2 *ᶠ a) *ᶠ (natCastK 2 *ᶠ a)) *ᶠ (x *ᶠ x) := by
              rw [mul_assoc (natCastK 2 *ᶠ a) x (natCastK 2 *ᶠ a *ᶠ x),
                  mul_comm x (natCastK 2 *ᶠ a *ᶠ x),
                  mul_assoc (natCastK 2 *ᶠ a) x x,
                  ← mul_assoc (natCastK 2 *ᶠ a) (natCastK 2 *ᶠ a) (x *ᶠ x)]
        _ = ((natCastK 2 *ᶠ natCastK 2 *ᶠ a) *ᶠ a) *ᶠ (x *ᶠ x) := by
              congr 1
              calc (natCastK 2 *ᶠ a) *ᶠ (natCastK 2 *ᶠ a)
                  = natCastK 2 *ᶠ (a *ᶠ (natCastK 2 *ᶠ a)) := mul_assoc _ _ _
                _ = natCastK 2 *ᶠ ((natCastK 2 *ᶠ a) *ᶠ a) := by
                      congr 1; rw [← mul_assoc a (natCastK 2) a, mul_comm a (natCastK 2)]
                _ = (natCastK 2 *ᶠ natCastK 2 *ᶠ a) *ᶠ a := by
                      rw [← mul_assoc (natCastK 2) (natCastK 2 *ᶠ a) a, ← mul_assoc (natCastK 2) (natCastK 2) a]
        _ = (natCastK 2 *ᶠ natCastK 2 *ᶠ a) *ᶠ (a *ᶠ (x *ᶠ x)) := mul_assoc _ _ _
    have huv : natCastK 2 *ᶠ (u *ᶠ v) = (natCastK 4 *ᶠ a) *ᶠ (c *ᶠ (x *ᶠ y)) := by
      change natCastK 2 *ᶠ ((natCastK 2 *ᶠ a *ᶠ x) *ᶠ (c *ᶠ y)) = (natCastK 4 *ᶠ a) *ᶠ (c *ᶠ (x *ᶠ y))
      rw [h4eq]
      calc natCastK 2 *ᶠ ((natCastK 2 *ᶠ a *ᶠ x) *ᶠ (c *ᶠ y))
          = (natCastK 2 *ᶠ (natCastK 2 *ᶠ a)) *ᶠ (x *ᶠ (c *ᶠ y)) := by
              rw [mul_assoc (natCastK 2 *ᶠ a) x (c *ᶠ y), ← mul_assoc (natCastK 2)]
        _ = (natCastK 2 *ᶠ natCastK 2 *ᶠ a) *ᶠ (c *ᶠ (x *ᶠ y)) := by
              rw [← mul_assoc (natCastK 2) (natCastK 2) a, ← mul_assoc x c y, mul_comm x c, mul_assoc c x y]
    have hvv : v *ᶠ v = (c *ᶠ c) *ᶠ (y *ᶠ y) := by
      change (c *ᶠ y) *ᶠ (c *ᶠ y) = (c *ᶠ c) *ᶠ (y *ᶠ y)
      rw [mul_assoc c y (c *ᶠ y), ← mul_assoc y c y, mul_comm y c, mul_assoc c y y, ← mul_assoc]
    have hlast : (natCastK 4 *ᶠ a *ᶠ b -ᶠ c *ᶠ c) *ᶠ (y *ᶠ y) =
        (natCastK 4 *ᶠ a) *ᶠ (b *ᶠ (y *ᶠ y)) -ᶠ (c *ᶠ c) *ᶠ (y *ᶠ y) := by
      rw [sub_mul, mul_assoc]
    change (natCastK 4 *ᶠ a) *ᶠ (a *ᶠ (x *ᶠ x) -ᶠ c *ᶠ (x *ᶠ y) +ᶠ b *ᶠ (y *ᶠ y)) =
        (u -ᶠ v) *ᶠ (u -ᶠ v) +ᶠ (natCastK 4 *ᶠ a *ᶠ b -ᶠ c *ᶠ c) *ᶠ (y *ᶠ y)
    rw [hsq_exp, huu, huv, hvv, hlast]
    rw [left_distrib, mul_sub]
    unfold fSub
    rw [add_assoc ((natCastK 4 *ᶠ a) *ᶠ (a *ᶠ (x *ᶠ x)) +ᶠ negF ((natCastK 4 *ᶠ a) *ᶠ (c *ᶠ (x *ᶠ y))))
        ((c *ᶠ c) *ᶠ (y *ᶠ y)),
        add_comm ((natCastK 4 *ᶠ a) *ᶠ (b *ᶠ (y *ᶠ y))) (negF ((c *ᶠ c) *ᶠ (y *ᶠ y))),
        ← add_assoc ((c *ᶠ c) *ᶠ (y *ᶠ y)) (negF ((c *ᶠ c) *ᶠ (y *ᶠ y))),
        add_right_neg, zero_add]
  have hdisc_nn : 𝟎 ≤ᶠ natCastK 4 *ᶠ a *ᶠ b -ᶠ c *ᶠ c := sub_nonneg_of_le hdisc
  have hrhs : 𝟎 ≤ᶠ ((natCastK 2 *ᶠ a *ᶠ x) -ᶠ (c *ᶠ y)) *ᶠ ((natCastK 2 *ᶠ a *ᶠ x) -ᶠ (c *ᶠ y)) +ᶠ
      (natCastK 4 *ᶠ a *ᶠ b -ᶠ c *ᶠ c) *ᶠ (y *ᶠ y) := by
    have h0 := add_le_add (sq_nonneg ((natCastK 2 *ᶠ a *ᶠ x) -ᶠ (c *ᶠ y)))
      (mul_nonneg hdisc_nn (sq_nonneg y))
    rw [zero_add] at h0
    exact h0
  rw [← hident] at hrhs
  exact nonneg_of_mul_pos_left h4a_pos hrhs

/-- Exact flux-monomial AM-GM slice shifting lemma over any linearly ordered field:
    For monomial weights lP, l0, lM >= 0 satisfying the midpoint identity l0^2 = lP * lM
    (as holds for l^{L+d}, l^L, l^{L-d} on R_{>=0}^6), whenever a > 0 and c^2 <= 4*a*b,
    we have a*lP - c*l0 + b*lM >= 0 without needing square roots. -/
theorem amgm_slice_shift_sound {a b c lP l0 lM : K}
    (ha : 𝟎 <ᶠ a)
    (hdisc : c *ᶠ c ≤ᶠ natCastK 4 *ᶠ a *ᶠ b)
    (hlP : 𝟎 ≤ᶠ lP) (hlM : 𝟎 ≤ᶠ lM)
    (hmid : l0 *ᶠ l0 = lP *ᶠ lM) :
    𝟎 ≤ᶠ a *ᶠ lP -ᶠ c *ᶠ l0 +ᶠ b *ᶠ lM := by
  rcases lt_or_eq_of_le hlP with hlP_pos | hlP_zero
  · have hq := amgm_square_nonneg (a := a) (b := b) (c := c) (x := lP) (y := l0) ha hdisc
    have hlP_mul : lP *ᶠ (a *ᶠ lP -ᶠ c *ᶠ l0 +ᶠ b *ᶠ lM) =
        a *ᶠ (lP *ᶠ lP) -ᶠ c *ᶠ (lP *ᶠ l0) +ᶠ b *ᶠ (l0 *ᶠ l0) := by
      rw [left_distrib, mul_sub]
      congr 1
      · congr 1
        · rw [← mul_assoc, mul_comm lP a, mul_assoc]
        · rw [← mul_assoc, mul_comm lP c, mul_assoc]
      · rw [← mul_assoc, mul_comm lP b, mul_assoc, hmid]
    rw [← hlP_mul] at hq
    exact nonneg_of_mul_pos_left hlP_pos hq
  · have hl0_sq : l0 *ᶠ l0 = 𝟎 := by
      rw [hmid, ← hlP_zero, zero_mul]
    have hl0 : l0 = 𝟎 := eq_zero_of_mul_self_eq_zero hl0_sq
    rw [← hlP_zero, hl0, mul_zero, mul_zero, sub_self, zero_add]
    have h4pos : (𝟎 : K) <ᶠ natCastK 4 := natCastK_pos (by decide)
    have h4a_pos : 𝟎 <ᶠ natCastK 4 *ᶠ a := mul_pos h4pos ha
    have h4ab_nn : 𝟎 ≤ᶠ (natCastK 4 *ᶠ a) *ᶠ b := le_trans (sq_nonneg c) hdisc
    have hb_nn : 𝟎 ≤ᶠ b := nonneg_of_mul_pos_left h4a_pos h4ab_nn
    exact mul_nonneg hb_nn hlM

/-- Positivstellensatz nonnegativity soundness:
    If D > 0, R >= 0, Q >= 0, a6Tilde >= 0, and D^k * H = R + Q * a6Tilde, then H >= 0. -/
theorem psatz_nonneg_of_identity {D H R Q a6Tilde : K} {k : Nat}
    (hD : 𝟎 <ᶠ D) (hR : 𝟎 ≤ᶠ R) (hQ : 𝟎 ≤ᶠ Q) (ha6 : 𝟎 ≤ᶠ a6Tilde)
    (hid : powK D k *ᶠ H = R +ᶠ Q *ᶠ a6Tilde) :
    𝟎 ≤ᶠ H := by
  have hrhs : 𝟎 ≤ᶠ R +ᶠ Q *ᶠ a6Tilde := by
    have h1 := add_le_add hR (mul_nonneg hQ ha6)
    rw [zero_add] at h1
    exact h1
  rw [← hid] at hrhs
  exact nonneg_of_mul_pos_left (powK_pos hD k) hrhs

/-- Positivstellensatz strict positivity soundness:
    If D > 0, R > 0, Q >= 0, a6Tilde >= 0, and D^k * H = R + Q * a6Tilde, then H > 0. -/
theorem psatz_pos_of_strict_remainder {D H R Q a6Tilde : K} {k : Nat}
    (hD : 𝟎 <ᶠ D) (hR : 𝟎 <ᶠ R) (hQ : 𝟎 ≤ᶠ Q) (ha6 : 𝟎 ≤ᶠ a6Tilde)
    (hid : powK D k *ᶠ H = R +ᶠ Q *ᶠ a6Tilde) :
    𝟎 <ᶠ H := by
  have hrhs : 𝟎 <ᶠ R +ᶠ Q *ᶠ a6Tilde := by
    have h1 := add_lt_add_of_lt_of_le hR (mul_nonneg hQ ha6)
    rw [zero_add] at h1
    exact h1
  rw [← hid] at hrhs
  have h0 : powK D k *ᶠ (𝟎 : K) <ᶠ powK D k *ᶠ H := by rw [mul_zero]; exact hrhs
  exact lt_of_mul_pos_left (powK_pos hD k) h0

/-- Finite sum strict positivity lifting: if every slice term is >= 0 and at least
    one slice term is strictly > 0, then the total sum is strictly > 0. -/
theorem sum_slices_strict_pos {n : Nat} {f : Fin n → K}
    (hnn : ∀ i : Fin n, 𝟎 ≤ᶠ f i)
    (hpos : ∃ j : Fin n, 𝟎 <ᶠ f j) :
    𝟎 <ᶠ finSum n f := by
  rcases hpos with ⟨j, hj⟩
  exact lt_of_lt_of_le hj (finSum_single_le hnn j)

/-- End-to-end slice-decomposition strict positivity theorem combining AM-GM squares
    and Positivstellensatz certificates across all flux slices. -/
theorem amgm_psatz_total_strict_pos {n m : Nat}
    {H_total : K} {sliceTerm : Fin n → K} {amgmTerm : Fin m → K}
    (hdecomp : H_total = finSum n sliceTerm +ᶠ finSum m amgmTerm)
    (hslices_nn : ∀ i : Fin n, 𝟎 ≤ᶠ sliceTerm i)
    (hslices_pos : ∃ j : Fin n, 𝟎 <ᶠ sliceTerm j)
    (hamgm_nn : ∀ e : Fin m, 𝟎 ≤ᶠ amgmTerm e) :
    𝟎 <ᶠ H_total := by
  rw [hdecomp]
  have h1 : 𝟎 <ᶠ finSum n sliceTerm := sum_slices_strict_pos hslices_nn hslices_pos
  have h2 : 𝟎 ≤ᶠ finSum m amgmTerm := finSum_nonneg hamgm_nn
  have h3 := add_lt_add_of_lt_of_le h1 h2
  rw [zero_add] at h3
  exact h3

end HurwitzAlgebra

end MapkHopfCert
