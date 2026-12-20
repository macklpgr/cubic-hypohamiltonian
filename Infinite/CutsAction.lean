import RingContract
import Mathlib.Data.Fintype.Pi

/- A uniform cut selects the same side at every marked R. Moving along the
   other side, each path ends at the L of the first subsequent mark. -/
namespace CubicCuts
open CubicRing Equiv

variable {m k : ℕ}

theorem rotate_ne (hm : 2 ≤ m) (x : Fin m) : finRotate m x ≠ x := by
  cases m with
  | zero => exact x.elim0
  | succ n =>
    intro h
    have hv := congrArg Fin.val h
    rw [coe_finRotate] at hv
    split at hv
    · next e => rw [e, Fin.val_last] at hv; omega
    · omega

/-- A step of the index walk. The first edge is on the uncut side.
    Switching back to the cut side gives the next index. -/
def step (m : ℕ) (b : Bool) : Perm (Fin m) :=
  (CubicRing.shift (!b)).trans (CubicRing.shift b).symm

theorem shift_step (b : Bool) (x : Fin m) :
    CubicRing.shift b (step m b x) = CubicRing.shift (!b) x :=
  (CubicRing.shift b).apply_symm_apply _

open scoped Fin.NatCast in
private theorem rotate_all (P : Fin m → Prop)
    (h : ∀ x, P x → P (finRotate m x)) (x y : Fin m) (hx : P x) : P y := by
  cases m with
  | zero => exact x.elim0
  | succ n =>
    have a (i : ℕ) : P (x + (i : Fin (n+1))) := by
      induction i with
      | zero => simpa using hx
      | succ i ih =>
        simpa only [Nat.cast_succ, ← add_assoc, finRotate_succ_apply] using h _ ih
    have hv (z : Fin (n+1)) : (z.val : Fin (n+1)) = z :=
      Fin.ext (Nat.mod_eq_of_lt z.isLt)
    have ha := a (y - x).val
    rw [hv, add_comm, sub_add_cancel] at ha
    exact ha

theorem step_all (b : Bool) (P : Fin m → Prop)
    (h : ∀ x, P x → P (step m b x)) (x y : Fin m) (hx : P x) : P y := by
  cases b
  · exact rotate_all P h x y hx
  · change ∀ x, P x → P ((finRotate m).symm x) at h
    by_contra hy
    apply rotate_all (fun i => ¬ P i) ?_ y x hy hx
    intro i hi hp
    apply hi
    simpa only [Equiv.symm_apply_apply] using h (finRotate m i) hp

/-- Nonempty interval in the directed cycle, with no marks in its interior.
    Neither endpoint is required to be marked. -/
inductive Gap (p : Perm (Fin m)) (S : Set (Fin m)) : Fin m → Fin m → Prop
  | one (x) : Gap p S x (p x)
  | more {x y} : p x ∉ S → Gap p S (p x) y → Gap p S x y

namespace Gap
variable {p : Perm (Fin m)} {S : Set (Fin m)} {x y z : Fin m}

theorem snoc (h : Gap p S x y) (hy : y ∉ S) : Gap p S x (p y) := by
  induction h with
  | one x => exact more hy (one _)
  | more h _ ih => exact more h (ih hy)

theorem rev (h : Gap p S x y) : Gap p.symm S y x := by
  induction h with
  | one x => simpa only [symm_apply_apply] using one (p := p.symm) (S := S) (p x)
  | more h _ ih => simpa only [symm_apply_apply] using ih.snoc h

theorem unique (h : Gap p S x y) (hy : y ∈ S) (g : Gap p S x z) (hz : z ∈ S) :
    y = z := by
  induction h generalizing z with
  | one x =>
    cases g with
    | one => rfl
    | more h _ => exact False.elim (h hy)
  | more h _ ih =>
    cases g with
    | one => exact False.elim (h hz)
    | more _ g => exact ih hy g hz

/-- A gap returning to its start encounters no other marks. -/
theorem singleton {b : Bool} (h : Gap (step m b) S x x) (hx : x ∈ S) (hy : y ∈ S) :
    y = x := by
  have extend (z) (hz : Gap (step m b) S x z) : Gap (step m b) S x (step m b z) := by
    by_cases e : z ∈ S
    · rw [hz.unique e h hx]; exact one x
    · exact hz.snoc e
  exact (step_all b _ extend x y h).unique hy h hx

end Gap

private theorem exists_next (b : Bool) (X : Slots m k) (i : Fin k) :
    ∃ j, Gap (step m b) (Set.range X) (X i) (X j) := by
  classical
  by_contra hn
  have extend (z) (hz : Gap (step m b) (Set.range X) (X i) z) :
      Gap (step m b) (Set.range X) (X i) (step m b z) := by
    apply hz.snoc
    rintro ⟨j,rfl⟩
    exact hn ⟨j,hz⟩
  exact hn ⟨i,step_all b _ extend _ (X i) (Gap.one (X i))⟩

noncomputable def nextLabel (b : Bool) (X : Slots m k) (i : Fin k) :=
  (exists_next b X i).choose

theorem next_gap (b : Bool) (X : Slots m k) (i : Fin k) :
    Gap (step m b) (Set.range X) (X i) (X (nextLabel b X i)) :=
  (exists_next b X i).choose_spec

private theorem next_injective (b : Bool) (X : Slots m k) :
    Function.Injective (nextLabel b X) := by
  intro i j h
  have hi := (next_gap b X i).rev
  rw [h] at hi
  exact X.injective (hi.unique (Set.mem_range_self _) (next_gap b X j).rev
    (Set.mem_range_self _))

noncomputable def output (b : Bool) (X : Slots m k) : Slots m k where
  toFun i := CubicRing.shift b (X (nextLabel b X i))
  inj' := (CubicRing.shift b).injective.comp (X.injective.comp (next_injective b X))

theorem output_range (b : Bool) (X : Slots m k) :
    Set.range (output b X) = Set.range (fun j => CubicRing.shift b (X j)) := by
  ext y
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨nextLabel b X j,rfl⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨i,rfl⟩ := Finite.surjective_of_injective (next_injective b X) j
    exact ⟨i,rfl⟩

/-- Knowing the output set recovers the input set. Reversing each gap
    then identifies the original label at each index. -/
private theorem output_injective (b : Bool) : Function.Injective (output (m := m) (k := k) b) := by
  intro X Y h
  have sets : Set.range X = Set.range Y := by
    have a := output_range b X
    rw [h, output_range] at a
    ext x
    have e := Set.ext_iff.mp a (CubicRing.shift b x)
    simpa only [Set.mem_range, Equiv.apply_eq_iff_eq] using e.symm
  apply Function.Embedding.ext
  intro j
  have last : X (nextLabel b X j) = Y (nextLabel b Y j) :=
    (CubicRing.shift b).injective (congrArg (fun Z : Slots m k => Z j) h)
  have hx := (next_gap b X j).rev
  rw [last,sets] at hx
  exact hx.unique (sets ▸ Set.mem_range_self j) (next_gap b Y j).rev (Set.mem_range_self _)

/-- Permutation of ordered tuples induced by the first subsequent marked index. -/
noncomputable def action (m : ℕ) : Action m := fun _ b =>
  Equiv.ofBijective (output b) (Finite.injective_iff_bijective.mp (output_injective b))

theorem action_apply (b : Bool) (X : Slots m k) (i : Fin k) :
    action m k b X i = CubicRing.shift b (X (nextLabel b X i)) := rfl

theorem action_range (X : Slots m k) (b : Bool) :
    Set.range (action m k b X) = Set.range (fun j => CubicRing.shift b (X j)) :=
  output_range b X

theorem action_noFixed (hk : 2 ≤ k) (X : Slots m k) (b : Bool) (j : Fin k) :
    action m k b X j ≠ CubicRing.shift b (X j) := by
  intro e
  have he := (CubicRing.shift b).injective ((action_apply b X j).symm.trans e)
  have h := next_gap b X j
  rw [he] at h
  letI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  obtain ⟨i,hi⟩ := exists_ne j
  exact hi (X.injective (h.singleton (Set.mem_range_self j) (Set.mem_range_self i)))

/-- The comparison of the two cuts rotates the set of positions by one. -/
theorem shift (Y : Slots m k) (j : Fin k) :
    ∃ u, (action m k false).symm (action m k true Y) j = finRotate m (Y u) := by
  let Z := (action m k false).symm (action m k true Y)
  have e : Set.range Z = Set.range (fun i => finRotate m (Y i)) := by
    calc
      _ = Set.range (action m k false Z) := (action_range Z false).symm
      _ = Set.range (action m k true Y) := by unfold Z; rw [apply_symm_apply]
      _ = _ := action_range Y true
  obtain ⟨u,hu⟩ := (show Z j ∈ Set.range (fun i => finRotate m (Y i)) by
    rw [← e]; exact Set.mem_range_self _)
  exact ⟨u,hu.symm⟩

end CubicCuts
