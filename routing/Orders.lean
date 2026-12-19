import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/- Parameter selection for the four rings. No graph or probabilistic assumptions. -/
namespace CubicOrders

private theorem scale (l : ℕ) (h : 64 ≤ l) :
    2^34 * (l+1)^2 ≤ 2^l := by
  induction l, h using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    rw [pow_succ (2:ℕ) l]
    have hsq : (l+1+1)^2 ≤ 2*(l+1)^2 := by nlinarith
    exact le_trans (Nat.mul_le_mul_left _ hsq) (by nlinarith)

private theorem fill (n r M T : ℕ) (he : Even n) (hr : r ≤ 2) (ht : 1 ≤ T)
    (hm : 1 ≤ M) (hbase : 8 * (M*(4*T+1)) ≤ n) (hs : 32*T^2 ≤ n) :
    ∃ a b : ℕ, b < T ∧ M+a < n ∧ M+b < n ∧
      4+2*r+2*((M+a)*T+M*T+M*T+(M+b)*(T+1)) = n := by
  let R := n/2-2-r-M*(4*T+1)
  have ht2 : 1 ≤ T^2 := by nlinarith
  have hs' : T*T ≤ R := by rw [← pow_two]; unfold R; omega
  have hq := (Nat.le_div_iff_mul_le ht).mpr hs'
  let b := R % T
  let a := R / T - b
  have hb : b < T := Nat.mod_lt R ht
  have hab : a+b = R/T := Nat.sub_add_cancel (by omega)
  have hR : a*T+b*(T+1) = R := by
    calc
      _ = b+T*(a+b) := by ring
      _ = R := by rw [hab]; exact Nat.mod_add_div R T
  have he' : n % 2 = 0 := by obtain ⟨k,hk⟩ := he; omega
  have heq : 4+2*r+2*((M+a)*T+M*T+M*T+(M+b)*(T+1)) = n := by
    rw [show (M+a)*T+M*T+M*T+(M+b)*(T+1) =
      M*(4*T+1)+(a*T+b*(T+1)) by ring, hR]
    unfold R
    omega
  have ha' : M+a ≤ (M+a)*T := Nat.le_mul_of_pos_right _ ht
  have hb' : M+b ≤ (M+b)*(T+1) := Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨a,b,hb,by omega,by omega,heq⟩

noncomputable def lg (x : ℝ) : ℝ := Real.log x / Real.log 2

private theorem width (n g : ℕ) (hn : 0 < n) (hL : 64 ≤ lg n)
    (hg : (g : ℝ) ≤ lg n - lg (lg n) - 24) :
    8192 * (⌊lg n⌋₊+1) * (1024*2^g) ≤ n := by
  have hp : 0 < lg n := by linarith
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn' : (0:ℝ) < n := by positivity
  have hl : lg n * Real.log 2 = Real.log n := div_mul_cancel₀ _ h2.ne'
  have hd : lg (lg n) * Real.log 2 = Real.log (lg n) := div_mul_cancel₀ _ h2.ne'
  have hbound : (2:ℝ)^(g+24)*lg n ≤ n := by
    apply (Real.log_le_log_iff (by positivity) hn').mp
    rw [Real.log_mul (by positivity) hp.ne', Real.log_pow]
    push_cast
    linarith [mul_le_mul_of_nonneg_right hg h2.le]
  have hw : (8192:ℝ) * (↑⌊lg n⌋₊+1) * (1024*2^g) ≤ n := by
    apply le_trans _ hbound
    rw [pow_add]
    have hf : (⌊lg n⌋₊:ℝ)+1 ≤ 2*lg n := by linarith [Nat.floor_le hp.le]
    linarith [mul_le_mul_of_nonneg_right hf (show (0:ℝ) ≤ 2^g by positivity)]
  exact_mod_cast hw

/-- Exact widths and lengths for all four rings, including the short-girth variants.
The strip length inequality is uniform in the eventual choice of width. -/
theorem parameters (n g r : ℕ) (hn : 2^64 ≤ n) (he : Even n) (hr : r ≤ 2)
    (hg : (g : ℝ) ≤ lg n - lg (lg n) - 24) :
    let M := 1024*2^(max g 8)
    let T := ⌈200*lg n⌉₊
    (∀ m : ℕ, 1 ≤ m → m ≤ n → 3*(1+⌈60*Real.log m⌉₊)+3 ≤ T) ∧
    ∃ a b : ℕ, b < T ∧ M+a < n ∧ M+b < n ∧
      4+2*r+2*((M+a)*T+M*T+M*T+(M+b)*(T+1)) = n := by
  let L := lg n
  let l := ⌊L⌋₊
  let T := ⌈200*L⌉₊
  let M := 1024*2^(max g 8)
  have hn0 : 0 < n := by omega
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn' : (0:ℝ) < n := by positivity
  have hL : 64 ≤ L := by
    apply (le_div_iff₀ h2).mpr
    have hl := Real.log_le_log (show (0:ℝ) < 2^64 by positivity)
      (show (2:ℝ)^64 ≤ n by exact_mod_cast hn)
    rw [Real.log_pow] at hl
    norm_num at hl
    exact hl
  have hL0 : 0 < L := by linarith
  have hl : 64 ≤ l := Nat.le_floor (by norm_num; exact hL)
  have hex : 2^l ≤ n := by
    have hpow : (2:ℝ)^l ≤ n := by
      apply (Real.log_le_log_iff (by positivity) hn').mp
      rw [Real.log_pow]
      exact (le_div_iff₀ h2).mp (Nat.floor_le hL0.le)
    exact_mod_cast hpow
  have hs := le_trans (scale l hl) hex
  have ht : 200*L ≤ (T:ℝ) := Nat.le_ceil _
  have ht0 : 1 ≤ T := by
    have : (1:ℝ) ≤ T := by linarith
    exact_mod_cast this
  have ht1 : T ≤ 200*(l+1) := by
    apply Nat.ceil_le.mpr
    push_cast
    have hf : L < (l:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  constructor
  · intro m hm hmn
    have hm0 : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hlog := Real.log_le_log (show (0:ℝ) < m by linarith)
       (show (m:ℝ) ≤ n by exact_mod_cast hmn)
    have hlog' : Real.log n ≤ L := by
      have hx : L * Real.log 2 = Real.log n := div_mul_cancel₀ _ h2.ne'
      linarith [mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)) hL0.le]
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 60*Real.log m from
      mul_nonneg (by norm_num) (Real.log_nonneg hm0))
    have : (3:ℝ)*(1+↑⌈60*Real.log m⌉₊)+3 ≤ T := by linarith
    exact_mod_cast this
  · have hw : 8192*(l+1)*M ≤ n := by
      unfold M
      by_cases h : 8 ≤ g
      · rw [max_eq_left h]
        exact width n g hn0 hL hg
      · rw [max_eq_right (by omega)]
        nlinarith
    apply fill n r M T he hr ht0 (by unfold M; exact Nat.succ_le_of_lt (by positivity))
    · apply le_trans _ hw
      rw [mul_comm M, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    · have hsq := Nat.pow_le_pow_left ht1 2
      nlinarith
#print axioms parameters
end CubicOrders
