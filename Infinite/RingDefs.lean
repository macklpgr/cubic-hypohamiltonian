import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fintype.Perm

namespace CubicRing
open Equiv
abbrev V (m : ℕ) := ℕ × Bool × Fin m
abbrev E (m : ℕ) := V m × V m
abbrev Layer (m : ℕ) := ℕ × Perm (Fin m)
abbrev Slots (m k : ℕ) := Fin k ↪ Fin m

variable {m k : ℕ}
def L (t : ℕ) (i : Fin m) : V m := (t,false,i)
def R (t : ℕ) (i : Fin m) : V m := (t,true,i)
def shift (b : Bool) : Perm (Fin m) := if b then finRotate m else Equiv.refl _
def side (m t : ℕ) (b : Bool) : List (E m) :=
  (List.finRange m).map fun i => (R t i,L t (shift b i))
def cycle (m t : ℕ) : List (E m) := side m t false ++ side m t true
def layerVs (m t : ℕ) : List (V m) :=
  (List.finRange m).map (L t) ++ (List.finRange m).map (R t)
def link (s : Layer m) (t : ℕ) : List (E m) :=
  (List.finRange m).map fun i => (L s.1 i,R t (s.2 i))
def vertices (ls : List (Layer m)) : List (V m) :=
  ls.flatMap fun s => layerVs m s.1
/-- Every layer in the list contributes its cycle and outgoing link.
    Last layer points to the supplied label. -/
def block : List (Layer m) → ℕ → List (E m)
  | [], _ => []
  | s :: ss, t => cycle m s.1 ++ link s ((ss.map Prod.fst).headD t) ++ block ss t
def ring (ls : List (Layer m)) : List (E m) := block ls ((ls.map Prod.fst).headD 0)

/-- Permutations needed to define the universal routing predicate.
    Use the same cut operation for every layer. -/
abbrev Action (m : ℕ) := ∀ k : ℕ, Bool → Perm (Slots m k)
def across (p : Perm (Fin m)) (X : Slots m k) : Slots m k := X.trans p.toEmbedding
def run (F : Action m) : List (Layer m) → Slots m k → Slots m k → Prop
  | [], X, Y => X = Y
  | s::ss, X, Y => ∃ b : Bool, run F ss (across s.2 (F k b X)) Y
/-- Includes relabelling by the matching immediately after the strip. -/
def Universal (F : Action m) (ls : List (Layer m)) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ X Y : Slots m k, run F ls X Y

/-- Edges retained in a layer after a uniform cut. -/
def chosen (t : ℕ) (b : Bool) (X : Slots m k) : List (E m) :=
  (cycle m t).filter fun e => !(decide (∃ j, e = (R t (X j), L t (shift b (X j)))))
end CubicRing
