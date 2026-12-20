import RingDegree
namespace CubicRing
open Cubic Equiv
variable {m : ℕ} {s t : Layer m} {ss : List (Layer m)}

theorem splitPiece (hm : 5 ≤ m) (nd : ((s::t::ss).map Prod.fst).Nodup) (i : Fin m) :
    (ring (s::t::ss)).Perm ((piece s t ss i).es ++
      spokes (R s.1 i) (L s.1 i) (piece s t ss i).port) :=
  ringSplit hm (List.nodup_cons.mp nd).1 (allDistinct nd) (ringD _) i

theorem degSpokes (x y z : V m) (π : Port → V m) :
    deg (spokes x y π) z = 3 * [x,y].count z + (ports.map π).count z := by
  simp only [spokes,ports,List.map_cons,List.map_nil,degCons,degNil,List.count_cons,
    List.count_nil,beq_iff_eq]
  omega

theorem cubicPiece (hm : 5 ≤ m) (nd : ((s::t::ss).map Prod.fst).Nodup) (i : Fin m)
    (v : V m) : deg (piece s t ss i).es v + (ports.map (piece s t ss i).port).count v =
        3 * (piece s t ss i).vs.count v := by
  have z := degPerm (splitPiece hm nd i) v
  rw [ringD,degApp,degSpokes] at z
  change _ = 3 * (((vertices (s::t::ss)).erase (R s.1 i)).erase (L s.1 i)).count v
  simp only [List.count_cons,List.count_nil,beq_iff_eq,List.count_erase] at z ⊢
  split_ifs at z ⊢ <;> omega

theorem valid (hm : 5 ≤ m) (nd : ((s::t::ss).map Prod.fst).Nodup) (i : Fin m) :
    (piece s t ss i).Valid := by
  refine ⟨((allDistinct nd).erase _).erase _,
    ports_distinct (List.nodup_cons.mp nd).1 i,
    ports_in hm nd i,?_,balanced s t ss i,?_,?_⟩
  · intro j
    fin_cases j <;> rfl
  · intro e he
    exact bipRing _ _ (List.mem_filter.mp he).1
  · intro v
    simp only [instEq]
    exact cubicPiece hm nd i v

#print axioms valid
#print axioms splitPiece
#print axioms pieceLength
end CubicRing
