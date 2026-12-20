import RungTransfer

namespace Cubic.Rung
open List WithPair
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 5000

def out (s : Bool) := (x,old (a s))
def back := (y,old (0 : Port))
def rung := (x,y)

-- Every route is specified by old pairing, selected auxiliary edges and
-- requested new pairing. All six possible interface cut bits are checked.
theorem fit02 (s : Bool) : Fits [out s,back] s [(0,a s)] [(0,2)] pair := by
  cases s <;> decide +kernel
theorem fit03 (s : Bool) : Fits [back,rung] s [(0,b s)] [(0,3)] pair := by
  cases s <;> decide +kernel
theorem fit12 (s : Bool) : Fits [out s,rung] s [(1,a s)] [(1,2)] pair := by
  cases s <;> decide +kernel
theorem fit13 (s : Bool) : Fits (span s) s [(0,1),(2,3)] [(1,3)] pair := by
  cases s <;> decide +kernel

theorem fitSame (s : Bool) : Fits [out s,back] s [(0,b s),(1,a s)] [(0,1),(2,3)] pair := by
  cases s <;> decide +kernel
theorem fitCross (s : Bool) : Fits [rung] s [(1,b s)] [(0,2),(1,3)] pair := by
  cases s <;> decide +kernel
theorem fitAlt (s : Bool) : Fits [out s,back] s [(0,1),(2,3)] [(0,3),(1,2)] pair := by
  cases s <;> decide +kernel

theorem fitX (s : Bool) : Fits [back] s [(0,b s)] [(2,3)] [true] := by
  cases s <;> decide +kernel
theorem fitY (s : Bool) : Fits [out s] s [(1,a s)] [(0,1)] [false] := by
  cases s <;> decide +kernel
theorem fitD0 (s : Bool) : Fits [out s,rung] s [(2,3)] [(2,3)] pair := by
  cases s <;> decide +kernel
theorem fitD1 (s : Bool) : Fits [back,rung] s [(0,1)] [(0,1)] pair := by
  cases s <;> decide +kernel

variable {V : Type} [DecidableEq V] (P : Piece V)

theorem eraseOld (s : Bool) (v : V) :
    (extend P s).vs.erase (old v) = living pair (P.vs.erase v) := by
  change (living _ _).erase _ = _
  unfold living
  rw [List.erase_append_right _ (by simp), List.map_erase oldInj]

theorem flexible (s : Bool) (hp : P.Flexible)
    (h : P.Cover P.vs [(0,b s),(1,a s)]) :
    (extend P s).Flexible ∧ (extend P s).Cover (extend P s).vs [(0,3),(1,2)] := by
  have ha : side (a s) = true := by cases s <;> rfl
  have hb : side (b s) = true := by cases s <;> rfl
  refine ⟨⟨?_,transfer P (fitSame s) h,transfer P (fitCross s) (hp.path 1 _ rfl hb),?_⟩,
    transfer P (fitAlt s) hp.same⟩
  · intro i j h1 h2
    have lo : ∀ i : Port, side i = false → i = 0 ∨ i = 1 := by decide
    have hi : ∀ i : Port, side i = true → i = 2 ∨ i = 3 := by decide
    rcases lo i h1 with rfl|rfl <;> rcases hi j h2 with rfl|rfl
    · exact transfer P (fit02 s) (hp.path 0 _ rfl ha)
    · exact transfer P (fit03 s) (hp.path 0 _ rfl hb)
    · exact transfer P (fit12 s) (hp.path 1 _ rfl ha)
    · exact transfer P (fit13 s) hp.same
  · rintro (c|v) hv
    · cases c
      · exact transfer P (fitX s) (hp.path 0 _ rfl hb)
      · exact transfer P (fitY s) (hp.path 1 _ rfl ha)
    · have d := hp.deletion v ((oldMem _ _ _).mp hv)
      rw [eraseOld]
      change (extend P s).Cover _ [others (P.col v)]
      cases hc : P.col v
      · rw [hc] at d
        exact transfer P (fitD0 s) d
      · rw [hc] at d
        exact transfer P (fitD1 s) d

#print axioms flexible
end Cubic.Rung
