import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The potential proof for simultaneous routing. All sums count equally likely
link choices, without any independence assumption across inputs or layers. -/

open Finset
namespace Cubic

noncomputable def V (N s : ℝ) := (N - s) / s

theorem drop (N s d : ℝ) (hs : 0 < s) (hN : s ≤ N) (hd : 0 ≤ d) (hu : d ≤ s) :
    V N (s + d) ≤ V N s - (N / (2 * s^2)) * d := by
  have h := mul_nonneg (mul_nonneg (hs.trans_le hN).le hd) (sub_nonneg.mpr hu)
  unfold V
  field_simp
  nlinarith

theorem drift (N s : ℝ) (hs : 0 < s) :
    V N s - (N / (2 * s^2)) * (min s (N-s) / 3) ≤ 5/6 * V N s := by
  unfold V
  field_simp
  rcases le_total s (N-s) with h|h
  · rw [min_eq_left h]
    nlinarith
  · rw [min_eq_right h]
    nlinarith [sq_nonneg (N - s)]

theorem contract {L : Type*} (A : Finset L) (N s : ℝ) (d : L → ℝ)
    (hs : 0 < s) (hN : s ≤ N) (hd : ∀ l ∈ A, 0 ≤ d l ∧ d l ≤ s)
    (hg : (A.card : ℝ) * (min s (N-s) / 3) ≤ ∑ l ∈ A, d l) :
    ∑ l ∈ A, V N (s + d l) ≤ A.card * (5/6 * V N s) := by
  have hpos : 0 ≤ N / (2 * s^2) := by
    have := hs.trans_le hN
    positivity
  calc
    _ ≤ ∑ l ∈ A, (V N s - (N / (2 * s^2)) * d l) :=
      sum_le_sum fun l hl => drop N s (d l) hs hN (hd l hl).1 (hd l hl).2
    _ = (A.card : ℝ) * V N s - (N / (2 * s^2)) * ∑ l ∈ A, d l := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sum]
    _ ≤ A.card * (V N s - (N / (2 * s^2)) * (min s (N-s) / 3)) := by
      linarith [mul_le_mul_of_nonneg_left hg hpos]
    _ ≤ _ := mul_le_mul_of_nonneg_left (drift N s hs) (by positivity)

open Real in
theorem rate (m : ℝ) (hm : 3 < m) :
    (5/6 : ℝ)^⌈60 * log m⌉₊ * (3 * m^6) < 1 / m^3 := by
  have h : 0 < m := by linarith
  have he : (5/6 : ℝ) ≤ exp (-1/6) := by linarith [add_one_le_exp (-1/6)]
  calc
    _ ≤ exp (-1/6)^⌈60 * log m⌉₊ * (3 * m^6) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) he _) (by positivity)
    _ ≤ exp (-((10:ℕ) * log m)) * (3 * m^6) := by
      rw [← exp_nat_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply exp_le_exp.mpr
      push_cast
      linarith [Nat.le_ceil (60 * log m)]
    _ < _ := by
      rw [exp_neg, exp_nat_mul, exp_log h]
      field_simp
      linarith

/-- A legal history of exactly n transitions. The state can encode the entire
partial construction, and each state has its own finite set of legal links. -/
inductive Run {S L : Type*} (links : S → Finset L) (next : S → L → S) (start : S) :
    ℕ → S → Prop
  | nil : Run links next start 0 start
  | step {n x l} : Run links next start n x → l ∈ links x →
      Run links next start (n+1) (next x l)

variable {S L I : Type*}

theorem iterate (links : S → Finset L) (next : S → L → S) (W : S → ℝ)
    (hlinks : ∀ x, (links x).Nonempty)
    (hW : ∀ x, ∑ l ∈ links x, W (next x l) ≤ (links x).card * (5/6 * W x))
    (start : S) (n : ℕ) :
    ∃ x, Run links next start n x ∧ W x ≤ (5/6)^n * W start := by
  induction n with
  | zero => exact ⟨start, .nil, by simp⟩
  | succ n ih =>
    obtain ⟨x, hx, hw⟩ := ih
    have h : ∃ l ∈ links x, W (next x l) ≤ 5/6 * W x := by
      by_contra! bad
      have hlt := sum_lt_sum_of_nonempty (hlinks x) bad
      rw [sum_const, nsmul_eq_mul] at hlt
      exact (hW x).not_gt hlt
    obtain ⟨l, hl, hwl⟩ := h
    refine ⟨_, .step hx hl, hwl.trans ?_⟩
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left hw (by norm_num)

/-- The index set combines all ordered starting tuples for all three sizes. -/
theorem simultaneous (m : ℝ) (hm : 3 < m)
    (links : S → Finset L) (next : S → L → S) (hlinks : ∀ x, (links x).Nonempty)
    (inputs : Finset I) (hcount : (inputs.card : ℝ) ≤ 3 * m^3)
    (N : I → ℕ) (hN : ∀ i ∈ inputs, (N i : ℝ) ≤ m^3)
    (s : S → I → ℕ) (hs : ∀ x i, i ∈ inputs → 1 ≤ s x i ∧ s x i ≤ N i)
    (hstep : ∀ x i, i ∈ inputs → ∀ l ∈ links x,
      s x i ≤ s (next x l) i ∧ s (next x l) i ≤ 2 * s x i)
    (hg : ∀ x i, i ∈ inputs →
      ((links x).card : ℝ) * (min (s x i : ℝ) (N i - (s x i : ℝ)) / 3) ≤
        ∑ l ∈ links x, ((s (next x l) i : ℝ) - s x i))
    (start : S) :
    ∃ x, Run links next start ⌈60 * Real.log m⌉₊ x ∧ ∀ i ∈ inputs, s x i = N i := by
  have hm0 : 0 < m := by linarith
  have bounds (x : S) (i : I) (hi : i ∈ inputs) :
      1 ≤ (s x i : ℝ) ∧ (s x i : ℝ) ≤ N i := by exact_mod_cast hs x i hi
  let W := fun x => ∑ i ∈ inputs, V (N i) (s x i)
  have hW (x : S) : ∑ l ∈ links x, W (next x l) ≤ (links x).card * (5/6 * W x) := by
    unfold W
    rw [sum_comm, mul_sum, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have b := bounds x i hi
    have hh := contract (links x) (N i) (s x i) (fun l => (s (next x l) i : ℝ) - s x i)
      (by linarith [b.1]) b.2 (by
        intro l hl
        have h : (s x i : ℝ) ≤ s (next x l) i ∧ (s (next x l) i : ℝ) ≤ 2 * s x i := by
          exact_mod_cast hstep x i hi l hl
        constructor <;> linarith [h.1, h.2]) (hg x i hi)
    simpa only [add_sub_cancel] using hh
  have hw : W start ≤ 3 * m^6 := by
    calc
      _ ≤ inputs.card • (m^3) := by
        refine sum_le_card_nsmul _ _ _ fun i hi => ?_
        obtain ⟨h1, _⟩ := bounds start i hi
        apply le_trans _ (hN i hi)
        apply (div_le_iff₀ (by linarith : 0 < (s start i : ℝ))).mpr
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (N i)) (sub_nonneg.mpr h1)]
      _ ≤ (3 * m^3) * m^3 := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = _ := by ring
  obtain ⟨x, hx, hwx⟩ := iterate links next W hlinks hW start ⌈60 * Real.log m⌉₊
  have small : W x < 1 / m^3 :=
    (hwx.trans (mul_le_mul_of_nonneg_left hw (by positivity))).trans_lt (rate m hm)
  refine ⟨x, hx, fun i hi => ?_⟩
  have hv (j : I) (hj : j ∈ inputs) : 0 ≤ V (N j) (s x j) :=
    div_nonneg (sub_nonneg.mpr (bounds x j hj).2) (by positivity)
  have hlt := (single_le_sum hv hi).trans_lt small
  obtain ⟨h1, h2⟩ := bounds x i hi
  by_contra bad
  have h3 : s x i + 1 ≤ N i := Nat.lt_of_le_of_ne (hs x i hi).2 bad
  have h4 : (s x i : ℝ) + 1 ≤ N i := by exact_mod_cast h3
  apply hlt.not_ge
  apply (div_le_div_iff₀ (by positivity : 0 < m^3) (by linarith : 0 < (s x i : ℝ))).mpr
  nlinarith [hN i hi, mul_nonneg (sub_nonneg.mpr h4) (show 0 ≤ m^3 by positivity)]

#print axioms contract
#print axioms rate
#print axioms simultaneous

section Cut
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

omit [Fintype Ω] in
theorem escapes (p : Equiv.Perm Ω) (T : Finset Ω) :
    #((T.image p) \ T) = ∑ x ∈ T, if p x ∉ T then 1 else 0 := by
  have he : (T.image p) \ T = (T.filter (fun x => p x ∉ T)).image p := by
    ext y
    simp only [mem_sdiff, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩, hh⟩
      exact ⟨x, ⟨hx,hh⟩, rfl⟩
    · rintro ⟨x,⟨hx,hh⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩, hh⟩
  rw [he, card_image_of_injective _ p.injective, card_filter]

theorem reverse_cut (p : Equiv.Perm Ω) (T : Finset Ω) :
    #((Tᶜ.image p) \ Tᶜ) = #((T.image p) \ T) := by
  have he : (Tᶜ.image p) \ Tᶜ = T \ T.image p := by
    ext y
    simp [Equiv.apply_eq_iff_eq_symm_apply, and_comm]
  rw [he, card_sdiff, card_sdiff, card_image_of_injective _ p.injective, inter_comm]

/-- Equation (2) in finite counting form. -/
def Mix (A : Finset L) (p : L → Equiv.Perm Ω) : Prop :=
  ∀ T : Finset Ω, 2 * T.card ≤ Fintype.card Ω → ∀ x ∈ T,
    3 * #{l ∈ A | p l x ∈ T} ≤ 2 * A.card

theorem small_cut (A : Finset L) (p : L → Equiv.Perm Ω) (mix : Mix A p)
    (T : Finset Ω) (ht : 2 * T.card ≤ Fintype.card Ω) :
    A.card * T.card ≤ 3 * ∑ l ∈ A, #((T.image (p l)) \ T) := by
  simp_rw [escapes]
  rw [sum_comm, mul_sum]
  calc
    _ = ∑ _x ∈ T, A.card := by simp [mul_comm]
    _ ≤ _ := by
      refine sum_le_sum fun x hx => ?_
      have h := mix T ht x hx
      rw [card_filter] at h
      have he : (∑ l ∈ A, if p l x ∈ T then 1 else 0) +
          (∑ l ∈ A, if p l x ∉ T then 1 else 0) = A.card := by
        rw [← sum_add_distrib]
        calc
          _ = ∑ _l ∈ A, 1 := by
            refine sum_congr rfl fun l _ => ?_
            by_cases hu : p l x ∈ T <;> simp [hu]
          _ = _ := by simp
      omega

theorem growth (A : Finset L) (p : L → Equiv.Perm Ω) (mix : Mix A p) (T : Finset Ω) :
    (A.card : ℝ) * (min (T.card : ℝ) (Fintype.card Ω - (T.card : ℝ)) / 3) ≤
      ∑ l ∈ A, (#((T.image (p l)) \ T) : ℝ) := by
  have hc : min T.card (Fintype.card Ω - T.card) * A.card ≤
      3 * ∑ l ∈ A, #((T.image (p l)) \ T) := by
    rw [mul_comm]
    by_cases h : 2 * T.card ≤ Fintype.card Ω
    · rw [min_eq_left (by omega)]
      exact small_cut A p mix T h
    · have hh := small_cut A p mix Tᶜ (by rw [card_compl]; omega)
      simp_rw [card_compl, reverse_cut] at hh
      rw [min_eq_right (by omega)]
      exact hh
  have hreal := (Nat.cast_le (α := ℝ)).mpr hc
  rw [Nat.cast_mul, Nat.cast_min, Nat.cast_sub (card_le_univ _), Nat.cast_mul,
    Nat.cast_sum] at hreal
  push_cast at hreal
  linarith

end Cut
#print axioms growth

/-- The two layer maps already include the link. Thus if a = f₀π and b = f₁π,
then b.trans a.symm is precisely π⁻¹ f₀⁻¹ f₁ π. -/
theorem increment {Ω : Type*} [DecidableEq Ω] (a b : Equiv.Perm Ω) (T : Finset Ω) :
    #(T.image a ∪ T.image b) = #((T.image (b.trans a.symm)) \ T) + T.card := by
  have he : (T.image (b.trans a.symm) ∪ T).image a = T.image a ∪ T.image b := by
    rw [image_union, image_image, union_comm]
    simp [Function.comp_def]
  rw [← he, card_image_of_injective _ a.injective, ← card_union_of_disjoint sdiff_disjoint,
    sdiff_union_self_eq_union]

#print axioms increment

/-- Simultaneous routing from (2). Ω i is the space of target tuples of the
same length as input i. A state records the graph and all current reachable sets.
We need only forward conjugates. Choices may differ between states. -/
theorem universal (m : ℝ) (hm : 3 < m)
    (links : S → Finset L) (next : S → L → S) (hlinks : ∀ x, (links x).Nonempty)
    (inputs : Finset I) (hcount : (inputs.card : ℝ) ≤ 3 * m^3)
    (Ω : I → Type*) [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (hN : ∀ i ∈ inputs, (Fintype.card (Ω i) : ℝ) ≤ m^3)
    (reach : S → (i : I) → Finset (Ω i))
    (hne : ∀ x i, i ∈ inputs → (reach x i).Nonempty)
    (a b : S → L → (i : I) → Equiv.Perm (Ω i))
    (hstep : ∀ x i, i ∈ inputs → ∀ l ∈ links x,
      reach (next x l) i = (reach x i).image (a x l i) ∪ (reach x i).image (b x l i))
    (hmix : ∀ x i, i ∈ inputs → Mix (links x) (fun l =>
      (b x l i).trans (a x l i).symm))
    (start : S) :
    ∃ x, Run links next start ⌈60 * Real.log m⌉₊ x ∧ ∀ i ∈ inputs, reach x i = univ := by
  have hs (x : S) (i : I) (hi : i ∈ inputs) :
      1 ≤ (reach x i).card ∧ (reach x i).card ≤ Fintype.card (Ω i) :=
    ⟨card_pos.mpr (hne x i hi), card_le_univ _⟩
  let p := fun x l i => (b x l i).trans (a x l i).symm
  have he (x : S) (i : I) (hi : i ∈ inputs) (l : L) (hl : l ∈ links x) :
      #(reach (next x l) i) = #(((reach x i).image (p x l i)) \ reach x i) + #(reach x i) := by
    rw [hstep x i hi l hl, increment]
  have hstep' (x : S) (i : I) (hi : i ∈ inputs) (l : L) (hl : l ∈ links x) :
      #(reach x i) ≤ #(reach (next x l) i) ∧ #(reach (next x l) i) ≤ 2 * #(reach x i) := by
    rw [he x i hi l hl]
    have hh := card_le_card (sdiff_subset (s := (reach x i).image (p x l i)) (t := reach x i))
    rw [card_image_of_injective _ (p x l i).injective] at hh
    omega
  have hg (x : S) (i : I) (hi : i ∈ inputs) :
      ((links x).card : ℝ) * (min ((reach x i).card : ℝ)
        (Fintype.card (Ω i) - ((reach x i).card : ℝ)) / 3) ≤
        ∑ l ∈ links x, (((reach (next x l) i).card : ℝ) - (reach x i).card) := by
    refine (growth _ _ (hmix x i hi) (reach x i)).trans_eq ?_
    refine sum_congr rfl fun l hl => ?_
    rw [he x i hi l hl, Nat.cast_add, add_sub_cancel_right]
  obtain ⟨x,hx,hh⟩ := simultaneous m hm links next hlinks inputs hcount _
    hN (fun x i => (reach x i).card) hs hstep' hg start
  exact ⟨x,hx,fun i hi => eq_univ_of_card _ (hh i hi)⟩

#print axioms universal
end Cubic

namespace Cubic

/-- Transfer a counting bound for unbundled tuples to the permutation space.
The encoding e can simply forget the injectivity proof of a tuple. -/
theorem mix_of_tuples {Ω α ι : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (A : Finset L) (p : L → Equiv.Perm Ω)
    (e : Ω → ι → α) (he : Function.Injective e)
    (hinj : ∀ x, Function.Injective (e x))
    (move : (ι → α) → L → (ι → α))
    (hmove : ∀ l ∈ A, ∀ x, e (p l x) = move (e x) l)
    (bound : ∀ X : ι → α, Function.Injective X → ∀ T : Finset (ι → α),
      (∀ Z ∈ T, Function.Injective Z) → 2 * T.card ≤ Fintype.card α ^ Fintype.card ι →
      3 * #{l ∈ A | move X l ∈ T} ≤ 2 * A.card) :
    Mix A p := by
  intro T ht x _
  have hh : 2 * (T.image e).card ≤ Fintype.card α ^ Fintype.card ι := by
    rw [card_image_of_injective _ he, ← Fintype.card_fun]
    exact ht.trans (Fintype.card_le_of_injective e he)
  have hi : ∀ Z ∈ T.image e, Function.Injective Z := by
    intro Z hZ
    obtain ⟨y,_,rfl⟩ := mem_image.mp hZ
    exact hinj y
  apply le_trans _ (bound (e x) (hinj x) (T.image e) hi hh)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro l hl
  obtain ⟨ha, hm⟩ := mem_filter.mp hl
  exact mem_filter.mpr ⟨ha, mem_image.mpr ⟨p l x,hm,hmove l ha x⟩⟩

#print axioms mix_of_tuples
end Cubic
