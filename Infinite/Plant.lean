import PlantSafety
import PlantArc

namespace CubicRing

/-- Two planted edges create the prescribed circuit. Removing the
central root breaks it and leaves the required trace for odd girth. -/
theorem plant {m t d : ℕ} [NeZero m] (hd : 1 ≤ d)
    (ht : 3 ≤ t) (hm : 2*d+8 ≤ m) : Plant m t d :=
  ⟨PlantProof.high hm t, PlantProof.broken hm t,
    plantOct hd ht hm, plantArc hd ht hm⟩

#print axioms plant
end CubicRing
