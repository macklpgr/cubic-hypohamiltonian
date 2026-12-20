import RingBound
import LeadRemoval

namespace CubicRing
open Cubic
variable {m g : ℕ} {s t : Layer m} {ss xs ys : List (Layer m)} {F : Action m}

/-- The root layer is fixed. Two disjoint universal strips away from
    this layer suffice, since the only other deletion meets at most one. -/
theorem flexible (hf : CutSpec F) (hm : 5 ≤ m) (nd : ((s::t::ss).map Prod.fst).Nodup)
    (h : t::ss = xs ++ ys) (un₁ : Universal F xs) (un₂ : Universal F ys) (i : Fin m) :
    (piece s t ss i).Flexible := by
  have hv := allDistinct nd
  have hn := (List.nodup_cons.mp nd).1
  have un : Universal F (t::ss) := h.symm ▸ un₁.append ys
  exact ⟨intact hf hm un hn hv i, same hf hm un hn hv i, cross hf hm un hn hv i,
    by simp only [instEq]; exact extract (valid hm nd i) hv (deletions hf hm h un₁ un₂ hv i) (splitPiece hm nd i)⟩

theorem goodRing (hf : CutSpec F) (hm : 5 ≤ m) (nd : ((s::t::ss).map Prod.fst).Nodup)
    (h : t::ss = xs ++ ys) (un₁ : Universal F xs) (un₂ : Universal F ys) (i : Fin m)
    (high : High (g-1) (ring (s::t::ss))) (high2 : High g (piece s t ss i).es) :
    (piece s t ss i).Good g :=
  ⟨valid hm nd i,flexible hf hm nd h un₁ un₂ i,ringBound hm nd i high high2⟩
#print axioms flexible
#print axioms goodRing
end CubicRing
