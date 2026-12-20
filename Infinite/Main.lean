import Families
import Conventional

/- End-to-end statements using cyclic vertex lists for both girth and
Hamiltonicity. No matching, routing, piece or certificate hypotheses. -/
namespace Cubic
open CubicOrders

/-- Theorem 1. Every admissible pair of order and girth. -/
theorem prescribed_girth (n g : ℕ) (hn : 2^64 ≤ n) (he : Even n) (lo : 4 ≤ g)
    (hi : (g : ℝ) ≤ lg n - lg (lg n) - 24) : ConventionalGraph n g :=
  (prescribed n g hn he lo hi).conventional lo

/-- Theorem 2. Every even order from 124 has an example of girth eight. -/
theorem girth_eight (n : ℕ) (he : Even n) (hn : 124 ≤ n) : ConventionalGraph n 8 :=
  (everyEvenEight n he hn).conventional (by decide)

private theorem lgTwoPow (a : ℕ) : lg ((2:ℝ)^a) = a := by
  have h : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  rw [lg, Real.log_pow, mul_div_cancel_right₀ _ h]

/-- A concrete order shows that the logarithmic range contains every
integer girth from four onwards. -/
theorem every_girth (g : ℕ) (lo : 4 ≤ g) : ConventionalGraph (2^(2*(g+32))) g := by
  let a := g+32
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply prescribed_girth _ _ (Nat.pow_le_pow_right (by decide) (by omega)) _ lo
  · change (g : ℝ) ≤ lg ((2^(2*a) : ℕ) : ℝ) - lg (lg ((2^(2*a) : ℕ) : ℝ)) - 24
    rw [Nat.cast_pow, Nat.cast_ofNat, lgTwoPow]
    have bound : 2*a ≤ 2^(a+1) := by
      rw [pow_succ]
      have := Nat.lt_two_pow_self (n := a)
      omega
    have hle : lg ((2*a : ℕ) : ℝ) ≤ lg ((2:ℝ)^(a+1)) :=
      div_le_div_of_nonneg_right (Real.log_le_log
        (by have : 0 < 2*a := by unfold a; omega
            exact_mod_cast this) (by exact_mod_cast bound)) hp.le
    rw [lgTwoPow] at hle
    unfold a at hle ⊢
    push_cast at hle ⊢
    linarith
  · rw [show 2*(g+32) = 2*(g+32)-1+1 by omega,pow_succ]
    exact ⟨_,(mul_two _ : _ * 2 = _ + _)⟩

#check prescribed_girth
#check girth_eight
#check every_girth
#print axioms prescribed_girth
#print axioms girth_eight
#print axioms every_girth
end Cubic
