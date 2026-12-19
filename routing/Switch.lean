import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-! Counting uniform matchings. A link is an arbitrary finite family of
permutations. The graph input is a bound on the number of unsafe swaps
at each point of each matching. All probabilities are cross-multiplied. -/
namespace CubicSwitch
open Finset Equiv
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {F : Finset (Perm α)} {D : ℕ}

def SafeSwaps (F : Finset (Perm α)) (D : ℕ) : Prop :=
  ∀ p ∈ F, ∀ a, ∃ B : Finset α, B.card ≤ 2 * D ∧
    ∀ c ∉ B, p * swap a c ∈ F

def rate (α : Type) [Fintype α] (D : ℕ) := Fintype.card α - 2 * D - 7

def exposed (F : Finset (Perm α)) (s : Finset α) (v : α → α) :=
  F.filter fun p => ∀ i ∈ s, p i = v i

omit [Fintype α] in
theorem recover {a b c d : α} {p q : Perm α}
    (hp : p a = b) (hq : q a = b)
    (he : p * swap a c = q * swap a d) : p = q ∧ c = d := by
  have hcd : c = d := (q * swap a d).injective (by
    calc
      (q * swap a d) c = (p * swap a c) c := by rw [he]
      _ = (q * swap a d) d := by simp [hp,hq])
  subst d
  exact ⟨mul_right_cancel he, rfl⟩

/-- (1), with an arbitrary assignment to the exposed domain, including
infeasible assignments. The resulting bound is uniform in the image b. -/
theorem one (h : SafeSwaps F D) (s : Finset α) (v : α → α)
    (hs : s.card ≤ 6) {a : α} (ha : a ∉ s) (b : α) :
    rate α D * ((exposed F s v).filter fun p => p a = b).card ≤
      (exposed F s v).card := by
  classical
  let E := exposed F s v
  let A := E.filter fun p => p a = b
  let opts (p : Perm α) := (univ \ insert a s).filter fun c => p * swap a c ∈ F
  have many (p : Perm α) (hp : p ∈ A) : rate α D ≤ (opts p).card := by
    obtain ⟨B, hB, good⟩ := h p (mem_filter.mp (mem_filter.mp hp).1).1 a
    calc
      rate α D ≤ (univ : Finset α).card - (B ∪ insert a s).card := by
        have := card_union_le B (insert a s)
        rw [card_insert_of_notMem ha] at this
        rw [card_univ]
        unfold rate
        omega
      _ ≤ (univ \ (B ∪ insert a s)).card := le_card_sdiff (B ∪ insert a s) univ
      _ ≤ _ := card_le_card (by
        intro c hc
        simp only [mem_sdiff,mem_union,not_or] at hc
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hc.1,hc.2.2⟩,good c hc.2.1⟩)
  calc
    _ = ∑ _p ∈ A, rate α D := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ (A.sigma (α := fun _ => α) opts).card := by
      rw [card_sigma]
      exact sum_le_sum many
    _ ≤ _ := by
      apply card_le_card_of_injOn (fun x => x.1 * swap a x.2)
      · rintro ⟨p,c⟩ hx
        obtain ⟨hp,hc⟩ := mem_sigma.mp hx
        obtain ⟨hc',hf⟩ := mem_filter.mp hc
        refine mem_filter.mpr ⟨hf, fun i hi => ?_⟩
        have hic : i ≠ c := by
          rintro rfl
          exact (mem_sdiff.mp hc').2 (mem_insert_of_mem hi)
        rw [Perm.mul_apply, swap_apply_of_ne_of_ne (show i ≠ a from fun e => ha (e ▸ hi)) hic]
        exact (mem_filter.mp (mem_filter.mp hp).1).2 i hi
      · rintro ⟨p,c⟩ hx ⟨q,d⟩ hy he
        obtain ⟨rfl,rfl⟩ := recover (mem_filter.mp (mem_sigma.mp hx).1).2
          (mem_filter.mp (mem_sigma.mp hy).1).2 (c := c) (d := d) he
        rfl

#print axioms one

theorem extend (h : SafeSwaps F D) (s t : Finset α) (v : α → α)
    (hs : s.card + t.card ≤ 6) (hd : Disjoint s t) :
    rate α D ^ t.card * (exposed F (s ∪ t) v).card ≤ (exposed F s v).card := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [card_insert_of_notMem ha] at hs ⊢
    rw [disjoint_insert_right] at hd
    have sub : exposed F (s ∪ insert a t) v ⊆
        (exposed F (s ∪ t) v).filter fun p => p a = v a := by
      intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hp,fun i hi => he i ?_⟩,he a (by simp)⟩
      exact union_subset_union (Subset.refl _) (subset_insert a t) hi
    rw [pow_succ, mul_assoc]
    apply le_trans _ (ih (by omega) hd.2)
    apply Nat.mul_le_mul_left
    apply le_trans (Nat.mul_le_mul_left _ (card_le_card sub))
    exact one h _ _ (by have := card_union_le s t; omega) (by simp [ha,hd.1]) _

#print axioms extend

omit [DecidableEq α] in
theorem decimal (hm : 1024 * D ≤ 3 * Fintype.card α)
    (hm' : 16384 ≤ Fintype.card α) : 100 * Fintype.card α ≤ 101 * rate α D := by
  unfold rate
  omega

theorem byFibres {β γ : Type} [Fintype γ] [DecidableEq γ] {S U : Finset β}
    (f : β → γ) (A B : ℕ)
    (h : ∀ y, A * (U.filter fun p => f p = y).card ≤
      B * (S.filter fun p => f p = y).card) :
    A * U.card ≤ B * S.card := by
  have hf (V : Finset β) : ∑ y : γ, (V.filter fun p => f p = y).card = V.card := by
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  simpa only [← mul_sum, hf] using sum_le_sum (s := univ) (fun y _ => h y)

theorem byUnion {β γ : Type} [DecidableEq β] (I : Finset γ) (U : Finset β)
    (f : γ → Finset β) (A B : ℕ)
    (h : ∀ i ∈ I, A * (f i).card ≤ B)
    (hc : ∀ p ∈ U, ∃ i ∈ I, p ∈ f i) : A * U.card ≤ I.card * B := by
  calc
    _ ≤ A * (I.biUnion f).card := Nat.mul_le_mul_left A
      (card_le_card fun p hp => mem_biUnion.mpr (hc p hp))
    _ ≤ A * ∑ i ∈ I, (f i).card := Nat.mul_le_mul_left A card_biUnion_le
    _ ≤ _ := by rw [mul_sum]; simpa using sum_le_sum h

/-- Every matching edge meeting one of the two endpoint balls can be
charged to a distinct vertex. The graph argument supplies the ball bound
and the validity of a swap when both endpoints avoid both balls. -/
theorem ofBalls {V : Type} [DecidableEq V]
    (side : α ⊕ α ↪ V) (ball : Perm α → V → Finset V)
    (small : ∀ p ∈ F, ∀ x, (ball p x).card ≤ D)
    (valid : ∀ p ∈ F, ∀ a c,
      let U := ball p (side (.inl a)) ∪ ball p (side (.inr (p a)))
      side (.inl c) ∉ U → side (.inr (p c)) ∉ U → p * swap a c ∈ F) :
    SafeSwaps F D := by
  intro p hp a
  let U := ball p (side (.inl a)) ∪ ball p (side (.inr (p a)))
  let B := univ.filter fun c => side (.inl c) ∈ U ∨ side (.inr (p c)) ∈ U
  let pick (c : α) : α ⊕ α := if side (.inl c) ∈ U then .inl c else .inr (p c)
  have recov (c : α) : Sum.elim id p.symm (pick c) = c := by
    unfold pick
    split <;> simp
  refine ⟨B, ?_, ?_⟩
  · have hu : U.card ≤ 2 * D := by
      unfold U
      rw [two_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add (small p hp _) (small p hp _))
    refine le_trans (card_le_card_of_injOn (fun c => side (pick c)) ?_ ?_) hu
    · intro c hc
      obtain he | he := (mem_filter.mp hc).2
      · simp [pick,he]
      · by_cases hl : side (.inl c) ∈ U <;> simp [pick,hl,he]
    · intro c _ d _ he
      have := congrArg (Sum.elim id p.symm) (side.injective he)
      simpa only [recov] using this
  · intro c hc
    simp only [B,mem_filter,mem_univ,true_and,not_or] at hc
    exact valid p hp a c hc.1 hc.2

theorem oneInverse (h : SafeSwaps F D) (s : Finset α) (v : α → α)
    (hs : s.card ≤ 6) {b : α} (hb : b ∉ s.image v) (a : α) :
    rate α D * ((exposed F s v).filter fun p => p.symm b = a).card ≤
      (exposed F s v).card := by
  have eq : ((exposed F s v).filter fun p => p.symm b = a) =
      ((exposed F s v).filter fun p => p a = b) := by
    ext p
    simp only [mem_filter, Equiv.symm_apply_eq]
    simp [eq_comm]
  rw [eq]
  by_cases ha : a ∈ s
  · have em : ((exposed F s v).filter fun p => p a = b) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      obtain ⟨he,hp⟩ := mem_filter.mp hp
      exact hb (mem_image.mpr ⟨a,ha,((mem_filter.mp he).2 a ha).symm.trans hp⟩)
    simp [em]
  exact one h s v hs ha b

#print axioms ofBalls
#print axioms oneInverse
#print axioms decimal
end CubicSwitch
