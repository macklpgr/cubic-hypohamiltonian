import RungFlex
import RungBound

namespace Cubic
open Rung

/-- Two new vertices suffice for girth five, four for girth four.
    Exchanging the old ports of color one on the first step makes
    the required spanning pairings available after each extension.
    The distinguished trace always has new endpoints numbered 0,2. -/
theorem rung {V : Type} [DecidableEq V] {g : ℕ}
    (P : Piece V) (hp : P.Good 8) (hg : g = 4 ∨ g = 5) :
    ∃ (W : Type) (_ : DecidableEq W) (Q : Piece W),
      Q.Good g ∧ Q.Sharp g ∧ Q.vs.length = P.vs.length + 2 * (6-g) := by
  let A := extend P true
  have first := flexible P true hp.toFlexible hp.cross
  have newV : A.Valid := valid P hp.toValid true
  have b5 : A.Bound 5 := smallBound A (by decide) newV
    (span_high P true hp.toBound (by decide) (by decide))
  have trace := xyTrace P true
  rcases hg with rfl|rfl
  · let B := extend A false
    have second := flexible A false first.1 first.2
    have vv : B.Valid := valid A newV false
    have b4 : B.Bound 4 := smallBound B (by decide) vv
      (span_high A false b5 (by decide) (by decide))
    refine ⟨WithPair (WithPair V),inferInstance,B,⟨vv,second.1,b4⟩,fourSharp A trace,?_⟩
    unfold B A
    rw [Rung.length, Rung.length]
  · obtain ⟨F,sub,tr,len⟩ := trace
    refine ⟨WithPair V,inferInstance,A,⟨newV,first.1,b5⟩,Or.inr ⟨F,sub,tr,by omega⟩,?_⟩
    exact Rung.length P true

#print axioms rung
end Cubic
