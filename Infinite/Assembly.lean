import AssemblyGirth
import AssemblyObstruction

namespace Cubic
open Assembly

/-- Assemble B0, D0, B1 and D1. The distinguished piece D0 supplies
    a shortest cycle, possibly closed by a four-edge external path. -/
theorem assemble {V : Port → Type} [∀ i, DecidableEq (V i)] {g : ℕ}
    (P : ∀ i : Port, Piece (V i)) (good : ∀ i, (P i).Good g) (sharp : (P 1).Sharp g) :
    ExistsGraph (12 + (P 0).vs.length + (P 1).vs.length + (P 2).vs.length +
      (P 3).vs.length) g := by
  have val := fun i => (good i).toValid
  refine ⟨Vertex V, inferInstance, nodes P, edges P, ?_⟩
  exact ⟨nodesND P val, order P, cubic P val,
         girth P (fun i => (good i).toBound) sharp,
         nonham P val, deletion P val (fun i => (good i).toFlexible)⟩
#print axioms assemble
end Cubic
