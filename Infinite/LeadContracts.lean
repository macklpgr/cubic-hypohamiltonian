import RingPiece
import SafeCore

namespace CubicRing
open Cubic Equiv

def bare (m t : ℕ) : List (E m) := (List.range t).flatMap (cycle m)
def planted (m d : ℕ) [NeZero m] : List (E m) :=
  [(L 0 0, R 1 0), (L 0 1, R 1 (Fin.ofNat m d))]
/-- Full form of the planted girth problem. Plant at the beginning of the first
layer. Remove root index 2 for even girth, 0 for odd girth. -/
structure Plant (m t d : ℕ) [NeZero m] : Prop where
  high : High (2*d+4) (bare m t ++ planted m d)
  broken : High (2*d+5) (remove (R 0 0) (L 0 0) (bare m t ++ planted m d))
  oct : ∃ C, List.Sublist C (remove (R 0 2) (L 0 2) (bare m t ++ planted m d)) ∧
    Closed C ∧ C.length = 2*d+4
  arc : ∃ C, List.Sublist C (remove (R 0 0) (L 0 0) (bare m t ++ planted m d)) ∧
    (∀ v, Even (deg C v + [L 0 (1 : Fin m),R 1 0].count v)) ∧ C.length = 2*d+1

/-- Complete matching carrying both prescribed edges. -/
def FirstLink (m t d g : ℕ) [NeZero m] :=
  ∃ (p : Perm (Fin m)) (M : List (E m)), p 0 = 0 ∧ p 1 = (Fin.ofNat m d) ∧
    (link (0,p) 1).Perm (planted m d ++ M) ∧ CubicSafe.Safe g (bare m t ++ planted m d) M

end CubicRing
