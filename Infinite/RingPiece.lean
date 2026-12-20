import RingContract
namespace CubicRing
open Cubic
variable {m : ℕ}

def remove (x y : V m) (es : List (E m)) :=
  es.filter fun e => decide (e.1 ≠ x ∧ e.2 ≠ x ∧ e.1 ≠ y ∧ e.2 ≠ y)

def rootPort (s t a : Layer m) (i : Fin m) (j : Port) : V m :=
  if j = 0 then L s.1 (finRotate m i)
  else if j = 1 then L a.1 (a.2.symm i)
  else if j = 2 then R t.1 (s.2 i)
  else R s.1 ((finRotate m).symm i)

def piece (s t : Layer m) (ss : List (Layer m)) (i : Fin m) : Piece (V m) where
  vs := ((vertices (s :: t :: ss)).erase (R s.1 i)).erase (L s.1 i)
  es := remove (R s.1 i) (L s.1 i) (ring (s :: t :: ss))
  col := fun v => v.2.1
  port := rootPort s t (ss.getLastD t) i

def otherRoot (s : Layer m) (i : Fin m) (d : V m) : V m :=
  if d.2.1 then L s.1 i else R s.1 i

def RingDeletions (s t : Layer m) (ss : List (Layer m)) (i : Fin m) : Prop :=
  ∀ d ∈ (piece s t ss i).vs,
    Ham (((vertices (s :: t :: ss)).erase (otherRoot s i d)).erase d) (ring (s :: t :: ss))

end CubicRing
