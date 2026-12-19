import Std

/- The two-hole case with V universal. Contract the four paths through U to
vertices 0,1,2,3 in start order. At the start, the damaged layer can join
either 0 to 1 or 2 to 3. At the far end the actual ordering is arbitrary.
It joins a to b. The two remaining ends on each side are joined through V.
A colouring constant along all joins must be constant on all four paths. -/
namespace CubicEnds
abbrev Label := Fin 4

def oneCircuit (i j k l a b c d : Label) : Prop :=
  ∀ u v w z : Bool, let f := fun x : Label =>
    if x = 0 then u else if x = 1 then v else if x = 2 then w else z
    f i = f j → f a = f b → f k = f c → f l = f d → u = v ∧ v = w ∧ w = z

instance (i j k l a b c d : Label) : Decidable (oneCircuit i j k l a b c d) := by
  unfold oneCircuit
  infer_instance

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
theorem close_four :
    ∀ a b c d : Label, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (oneCircuit 0 1 2 3 a b c d ∨ oneCircuit 0 1 2 3 a b d c) ∨
      (oneCircuit 2 3 0 1 a b c d ∨ oneCircuit 2 3 0 1 a b d c) := by
  decide +kernel

#print axioms close_four
end CubicEnds
