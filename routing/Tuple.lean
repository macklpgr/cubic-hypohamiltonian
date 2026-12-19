import Switch
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.IntervalCases
namespace CubicSwitch
open Finset Equiv
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {F : Finset (Perm α)} {D : ℕ}

theorem pair (h : SafeSwaps F D) {a c : α} (ha : a ≠ c) (δ : α → α) :
    rate α D * (F.filter fun p => p c = δ (p a)).card ≤ F.card := by
  refine (byFibres (S := F) (U := F.filter fun p => p c = δ (p a))
    (fun p => p a) (rate α D) 1 ?_).trans (by simp)
  intro y
  have eq : (F.filter fun p => p c = δ (p a)).filter (fun p => p a = y) =
      (F.filter fun p => p a = y).filter (fun p => p c = δ y) := by
    ext p
    by_cases he : p a = y <;> simp [he]
  rw [eq]
  simpa [exposed] using
    one h {a} (fun _ => y) (by simp) (a := c) (by simp [Ne.symm ha]) (δ y)

def Bad (δ : α → α) (Y : ι → α) := ∃ i j, Y j = δ (Y i)

open scoped Classical in
theorem exceptional (h : SafeSwaps F D) {δ : α → α} (hd : ∀ x, δ x ≠ x)
    {X : ι → α} (hx : Function.Injective X) (hk : Fintype.card ι ≤ 3) :
    rate α D * (F.filter fun (p : Perm α) => Bad δ (p ∘ X)).card ≤ 6 * F.card := by
  let I := (univ : Finset ι).offDiag
  have hi : I.card ≤ 6 := by
    have : (univ : Finset ι).card ≤ 3 := by simpa
    unfold I
    rw [offDiag_card]
    generalize (univ : Finset ι).card = n at *
    interval_cases n <;> decide
  refine le_trans (byUnion I _ (fun ij => F.filter fun p =>
    p (X ij.2) = δ (p (X ij.1))) _ F.card ?_ ?_) (Nat.mul_le_mul_right _ hi)
  · exact fun ij hij => pair h (hx.ne (mem_offDiag.mp hij).2.2) δ
  · intro p hp
    obtain ⟨hf,i,j,he⟩ := mem_filter.mp hp
    refine ⟨(i,j),mem_offDiag.mpr ⟨mem_univ _,mem_univ _,?_⟩,mem_filter.mpr ⟨hf,he⟩⟩
    change i ≠ j
    rintro rfl
    exact hd _ he.symm

#print axioms exceptional

omit [DecidableEq ι] in
/-- Expose a tuple of preimages after observing X ↦ Y. This also
handles impossible prescribed preimages, whose count is zero. -/
theorem preimages (h : SafeSwaps F D) (X Y Z R : ι → α)
    (hz : Function.Injective Z) (hk : Fintype.card ι ≤ 3)
    (hd : ∀ i j, Y i ≠ R j) :
    rate α D ^ Fintype.card ι *
      ((F.filter fun p : Perm α => p ∘ X = Y).filter fun p : Perm α => p ∘ Z = R).card ≤
      (F.filter fun p : Perm α => p ∘ X = Y).card := by
  let E := F.filter fun p : Perm α => p ∘ X = Y
  let A := E.filter fun p : Perm α => p ∘ Z = R
  by_cases hem : A = ∅
  · change _ * A.card ≤ E.card
    simp [hem]
  obtain ⟨q,hq⟩ := nonempty_iff_ne_empty.mpr hem
  obtain ⟨he,hr⟩ := mem_filter.mp hq
  obtain ⟨_,hy⟩ := mem_filter.mp he
  subst Y R
  let s := univ.image X
  let t := univ.image Z
  have ht : t.card = Fintype.card ι := by
    unfold t
    rw [card_image_of_injective _ hz,card_univ]
  have hs : s.card + t.card ≤ 6 := by
    have : s.card ≤ Fintype.card ι := card_image_le.trans_eq card_univ
    omega
  have dis : Disjoint s t := by
    rw [Finset.disjoint_left]
    intro x hxs hxt
    obtain ⟨i,_,rfl⟩ := mem_image.mp hxs
    obtain ⟨j,_,hj⟩ := mem_image.mp hxt
    exact hd i j (congrArg q hj.symm)
  have eq1 : exposed F s q = E := by
    ext p
    simp [exposed,s,E,funext_iff]
  have eq2 : exposed F (s ∪ t) q = A := by
    ext p
    simp only [exposed,mem_filter,Finset.forall_mem_union]
    simp [s,t,A,E,funext_iff,and_assoc]
  have w := extend h s t q hs dis
  rw [ht,eq1,eq2] at w
  exact w

#print axioms preimages

def move (ρ : (ι → α) → (ι → α)) (X : ι → α) (p : Perm α) :=
  p.symm ∘ ρ (p ∘ X)

open scoped Classical in
theorem good (h : SafeSwaps F D) {δ : α → α}
    {ρ : (ι → α) → (ι → α)} (hr : ∀ Y j, ∃ i, ρ Y j = δ (Y i))
    (X : ι → α) (hk : Fintype.card ι ≤ 3)
    (T : Finset (ι → α)) (ht : ∀ Z ∈ T, Function.Injective Z) :
    rate α D ^ Fintype.card ι *
      (F.filter fun p : Perm α => ¬Bad δ (p ∘ X) ∧ move ρ X p ∈ T).card ≤
      T.card * F.card := by
  apply byFibres (fun p : Perm α => p ∘ X)
  intro Y
  by_cases hy : Bad δ Y
  · have em : ((F.filter fun p : Perm α => ¬Bad δ (p ∘ X) ∧ move ρ X p ∈ T).filter
        fun p : Perm α => p ∘ X = Y) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      obtain ⟨he,hpy⟩ := mem_filter.mp hp
      exact (mem_filter.mp he).2.1 (by rw [hpy]; exact hy)
    rw [em,card_empty,mul_zero]
    exact Nat.zero_le _
  have sep : ∀ i j, Y i ≠ ρ Y j := by
    intro i j he
    obtain ⟨u,hu⟩ := hr Y j
    exact hy ⟨u,i,he.trans hu⟩
  refine byUnion T _ (fun Z =>
    (F.filter fun p : Perm α => p ∘ X = Y).filter fun p : Perm α => p ∘ Z = ρ Y)
    _ _ (fun Z hz => preimages h X Y Z _ (ht Z hz) hk sep) ?_
  intro p hp
  obtain ⟨he,hpy⟩ := mem_filter.mp hp
  obtain ⟨hf,_,hm⟩ := mem_filter.mp he
  refine ⟨_,hm,mem_filter.mpr ⟨mem_filter.mpr ⟨hf,hpy⟩,?_⟩⟩
  funext i
  simp [move,hpy]

#print axioms good

theorem combine {m k L b u f t : ℕ} (hm : 16384 ≤ m) (hk : k ≤ 3)
    (hl : 100 * m ≤ 101 * L) (ht : 2 * t ≤ m^k)
    (hb : L * b ≤ 6 * f) (hu : L^k * u ≤ t * f) :
    3 * (b + u) ≤ 2 * f := by
  have hl' : 54 ≤ L := by omega
  have hb' : 9 * b ≤ f := by
    have := Nat.mul_le_mul_right b hl'
    omega
  have hpow : 9 * m^k ≤ 10 * L^k := by
    have hn : 9 * 101^k ≤ 10 * 100^k := by interval_cases k <;> decide
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 100^k by positivity)
    calc
      _ = 9 * (100 * m)^k := by rw [mul_pow]; ring
      _ ≤ 9 * (101 * L)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)
      _ = 9 * 101^k * L^k := by rw [mul_pow]; ring
      _ ≤ 10 * 100^k * L^k := Nat.mul_le_mul_right _ hn
      _ = _ := by ring
  have ht' : 9 * t ≤ 5 * L^k := by omega
  have hu' : 9 * u ≤ 5 * f := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < L^k by positivity)
    calc
      _ = 9 * (L^k * u) := by ring
      _ ≤ 9 * (t * f) := Nat.mul_le_mul_left _ hu
      _ = 9 * t * f := by ring
      _ ≤ (5 * L^k) * f := Nat.mul_le_mul_right _ ht'
      _ = _ := by ring
  omega

/-- (2). The shift can act in either direction. It suffices that every
output entry is a shifted input entry. In particular the order may depend on Y.
The size hypothesis follows from 2 |T| ≤ N and N ≤ m^k. -/
theorem tuple (h : SafeSwaps F D) (hm : 1024 * D ≤ 3 * Fintype.card α)
    (hm' : 16384 ≤ Fintype.card α) {δ : α → α} (hd : ∀ x, δ x ≠ x)
    {ρ : (ι → α) → (ι → α)} (hr : ∀ Y j, ∃ i, ρ Y j = δ (Y i))
    {X : ι → α} (hx : Function.Injective X) (hk : Fintype.card ι ≤ 3)
    (T : Finset (ι → α)) (ht : ∀ Z ∈ T, Function.Injective Z)
    (hs : 2 * T.card ≤ Fintype.card α ^ Fintype.card ι) :
    3 * (F.filter fun p : Perm α => move ρ X p ∈ T).card ≤ 2 * F.card := by
  classical
  let B := F.filter fun p : Perm α => Bad δ (p ∘ X)
  let U := F.filter fun p : Perm α => ¬Bad δ (p ∘ X) ∧ move ρ X p ∈ T
  have sub : (F.filter fun p : Perm α => move ρ X p ∈ T) ⊆ B ∪ U := by
    intro p hp
    obtain ⟨hf, hT⟩ := mem_filter.mp hp
    by_cases he : Bad δ (p ∘ X)
    · exact mem_union_left _ (mem_filter.mpr ⟨hf,he⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hf,he,hT⟩)
  refine (Nat.mul_le_mul_left 3 ((card_le_card sub).trans (card_union_le B U))).trans ?_
  exact combine hm' hk (decimal hm hm') hs (exceptional h hd hx hk) (good h hr X hk T ht)

#print axioms tuple

/-- The action on the space of ordered distinct tuples. -/
def conjugate (ρ : Perm (ι ↪ α)) (X : ι ↪ α) (p : Perm α) : ι ↪ α :=
  (ρ (X.trans p.toEmbedding)).trans p.symm.toEmbedding

/-- (2) directly on Ω = (ι ↪ α), with m and D as in the paper. -/
theorem ordered {g : ℕ} (hg : 4 ≤ g) (hm : 1024 * 2^g ≤ Fintype.card α)
    (h : SafeSwaps F (3 * 2^g)) {δ : α → α} (hd : ∀ x, δ x ≠ x)
    {ρ : Perm (ι ↪ α)} (hr : ∀ Y j, ∃ i, ρ Y j = δ (Y i))
    (X : ι ↪ α) (hk : Fintype.card ι ≤ 3)
    (T : Finset (ι ↪ α)) (hs : 2 * T.card ≤ Fintype.card (ι ↪ α)) :
    3 * (F.filter fun p => conjugate ρ X p ∈ T).card ≤ 2 * F.card := by
  classical
  let val : (ι ↪ α) → (ι → α) := fun Z => Z
  let r : (ι → α) → (ι → α) := fun Y =>
    if hi : Function.Injective Y then val (ρ ⟨Y,hi⟩) else δ ∘ Y
  have hr' (Y : ι → α) (j : ι) : ∃ i, r Y j = δ (Y i) := by
    unfold r
    split
    · next hi => exact hr ⟨Y,hi⟩ j
    · exact ⟨j,rfl⟩
  have ht : ∀ Z ∈ T.image val, Function.Injective Z := by
    intro Z hz
    obtain ⟨z,_,rfl⟩ := mem_image.mp hz
    exact z.injective
  have hs' : 2 * (T.image val).card ≤ Fintype.card α ^ Fintype.card ι := by
    apply le_trans ((Nat.mul_le_mul_left 2 card_image_le).trans hs)
    rw [← Fintype.card_fun]
    exact Fintype.card_le_of_injective val (fun _ _ he => Function.Embedding.ext (congrFun he))
  have hm' : 16384 ≤ Fintype.card α := by
    have : 2 ^ 4 ≤ 2 ^ g := Nat.pow_le_pow_right (by decide) hg
    omega
  have hD : 1024 * (3 * 2^g) ≤ 3 * Fintype.card α := by omega
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    (tuple h hD hm' hd hr' X.injective hk _ ht hs')
  intro p hp
  obtain ⟨hf,htp⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hf,mem_image.mpr ⟨_,htp,?_⟩⟩
  have inj : Function.Injective (p ∘ X) := p.injective.comp X.injective
  unfold move r
  rw [dif_pos inj]
  rfl

#print axioms ordered

/-- Both signs in (2) follow from just the *forward* underlying-set
identity. No condition on the ordering of ρ Y is used. -/
theorem bothSigns {g : ℕ} (hg : 4 ≤ g) (hm : 1024 * 2^g ≤ Fintype.card α)
    (h : SafeSwaps F (3 * 2^g)) {δ : Perm α} (hd : ∀ x, δ x ≠ x)
    {ρ : Perm (ι ↪ α)} (hr : ∀ Y, Set.range (ρ Y) = δ '' Set.range Y)
    (X : ι ↪ α) (hk : Fintype.card ι ≤ 3)
    (T : Finset (ι ↪ α)) (hs : 2 * T.card ≤ Fintype.card (ι ↪ α)) :
    (3 * (F.filter fun p => conjugate ρ X p ∈ T).card ≤ 2 * F.card) ∧
    (3 * (F.filter fun p => conjugate ρ.symm X p ∈ T).card ≤ 2 * F.card) := by
  constructor
  · refine ordered hg hm h hd ?_ X hk T hs
    intro Y j
    have hx : ρ Y j ∈ Set.range (ρ Y) := ⟨j,rfl⟩
    rw [hr] at hx
    obtain ⟨x,⟨i,rfl⟩,he⟩ := hx
    exact ⟨i,he.symm⟩
  · have hd' : ∀ x, δ.symm x ≠ x := by
      intro x he
      exact hd x ((congrArg δ he).symm.trans (δ.apply_symm_apply x))
    refine ordered hg hm h hd' ?_ X hk T hs
    intro Y j
    have hx : δ (ρ.symm Y j) ∈ δ '' Set.range (ρ.symm Y) := ⟨_,⟨j,rfl⟩,rfl⟩
    rw [← hr, ρ.apply_symm_apply] at hx
    obtain ⟨i,hi⟩ := hx
    exact ⟨i,δ.injective (hi.symm.trans (δ.apply_symm_apply _).symm)⟩

#print axioms bothSigns
end CubicSwitch
