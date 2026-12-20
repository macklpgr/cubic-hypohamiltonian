import Base
import Switch

namespace CubicSafe
open Cubic

variable {V : Type} [DecidableEq V]

/-- A short even selection cannot use any of the new edge occurrences. -/
def Safe (g : ℕ) (E M : Edges V) : Prop :=
  ∀ A B : Edges V, A.Sublist E → B.Sublist M → Closed (A ++ B) →
    (A ++ B).length < g → B = []

/-- Every small edge selection admits a cut separating the two pairs. -/
def Apart (g : ℕ) (H : Edges V) (a b c d : V) : Prop :=
  ∀ K : Edges V, K ⊆ H → K.length ≤ g →
    ∃ f : V → Bool, ConstOn K f ∧ f a = true ∧ f b = true ∧ f c = false ∧ f d = false
end CubicSafe
