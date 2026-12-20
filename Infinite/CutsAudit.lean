import Cuts

#print axioms CubicCuts.action
#print axioms CubicCuts.rotate_ne
#print axioms CubicCuts.action_range
#print axioms CubicCuts.action_noFixed
#print axioms CubicCuts.shift
#print axioms CubicCuts.degree
#print axioms CubicCuts.cut
#print axioms CubicCuts.spec

open CubicRing
variable {m : ℕ}

/- Match the explicit tuple size in the routing hypothesis. -/
example : ∀ k (Y : Slots m k) j, ∃ i,
    (CubicCuts.action m k false).symm (CubicCuts.action m k true Y) j = finRotate m (Y i) :=
  fun _ => CubicCuts.shift

/- A lone marked index can only return to its own cut. -/
example (X : Slots m 1) (b : Bool) (j : Fin 1) :
    CubicCuts.action m 1 b X j = shift b (X j) := by
  rw [CubicCuts.action_apply, Subsingleton.elim (CubicCuts.nextLabel b X j) j]

/- When every index is marked the intact side itself gives each path. -/
example (X : Slots m m) (b : Bool) (j : Fin m) :
    CubicCuts.action m m b X j = shift (!b) (X j) := by
  have hs := Finite.surjective_of_injective X.injective
  have h := (CubicCuts.next_gap b X j).unique (Set.mem_range_self _)
    (CubicCuts.Gap.one _) (hs _)
  rw [CubicCuts.action_apply, h, CubicCuts.shift_step]

/- Apply the contract as a consumer in the poles proof would. -/
example (hm : 5 ≤ m) (s : Layer m) (xs : List (Layer m)) (t : ℕ) (X : Slots m 4) :
    ∃ Y e, Strip s xs t X Y e ∧
      Set.range Y = Set.range (fun j => (s.2.trans (transport xs)) (X j)) :=
  plain_strip (CubicCuts.spec hm) (by decide) s xs t X
