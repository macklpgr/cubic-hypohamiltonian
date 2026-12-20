import Base
import RingDefs
/- A uniform cut determines a bijection on ordered positions. Its
   underlying set is fixed or moves forward by one. With at least two
   cuts no path ends at the opposite side of its own cut. Degree and
   connectivity of the retained edges certify the covering paths. -/
namespace CubicRing
open Cubic
variable {m k : ℕ}

def labels {α : Type} (f : Fin k → α) : List α := (List.finRange k).map f
structure CutSpec (F : Action m) : Prop where
  range : ∀ {k : ℕ} (X : Slots m k) (b : Bool), Set.range (F k b X) =
     Set.range (fun i => shift b (X i))
  noFixed : ∀ {k : ℕ}, 2 ≤ k → ∀ (X : Slots m k) (b : Bool) (j : Fin k),
     F k b X j ≠ shift b (X j)
  degree : ∀ {k : ℕ}, 1 ≤ k → ∀ (t : ℕ) (X : Slots m k) (b : Bool) (v : V m),
     deg (chosen t b X) v + (labels fun i => R t (X i)).count v +
       (labels fun i => L t (F k b X i)).count v = 2 * (layerVs m t).count v
  cut : ∀ {k : ℕ}, 1 ≤ k → ∀ (t : ℕ) (X : Slots m k) (b : Bool)
      (f : V m → Bool), ConstOn (chosen t b X) f →
     (∀ i, f (R t (X i)) = f (L t (F k b X i))) ∧
       ∀ v ∈ layerVs m t, ∃ i, f v = f (R t (X i))
end CubicRing
