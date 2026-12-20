import AssemblyLabels

namespace Cubic.Assembly
open List Node

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

variable {V : Port → Type} [∀ i, DecidableEq (V i)] (P : ∀ i : Port, Piece (V i))

omit [∀ i, DecidableEq (V i)] in
theorem edgeOrder : ∀ i, (left i,right i) ∈ Bag.pairs20 ∧ left i < right i := by decide

theorem internalTag (valid : ∀ i, (P i).Valid)
    (i : Port) (e : V i × V i) (h : e ∈ (P i).es) :
    liftE (code P) (orient P (liftE (inside i) e)) = (left i,right i) := by
  have ne := (valid i).bip e h
  have lt := (edgeOrder i).2
  unfold orient
  cases h₁ : (P i).col e.1 <;> cases h₂ : (P i).col e.2 <;>
    simp [liftE,code,inside,lab,h₁,h₂,lt.le,not_le.mpr lt] at ne ⊢

theorem externalTag (valid : ∀ i, (P i).Valid)
    (e : Node × Node) (h : e ∈ wiring) :
    liftE (code P) (orient P (liftE (glue P) e)) = liftE label e := by
  have lt := increasing e h
  simp [orient,liftE,glue_code P valid,lt.le]

theorem nonham (valid : ∀ i, (P i).Valid) : ¬ Ham (nodes P) (edges P) := by
  rintro ⟨C,sub,degree,conn⟩
  obtain ⟨R,L,hr,hl,hc⟩ := split_join P sub
  let insideEdges := ports.flatMap (fun i => (L i).map (liftE (inside i)))
  let I := (insideEdges.map (orient P)).map (liftE (code P))
  apply core_impossible P R (C.map (orient P)) I
  refine ⟨every_label P valid,single_count P,even_labels P valid,?_,?_,?_,?_,?_⟩
  · intro t ht
    obtain ⟨e,he,rfl⟩ := mem_map.mp ht
    exact Nat.ne_of_lt (increasing e he)
  · intro t ht
    obtain ⟨e,he,rfl⟩ := mem_map.mp ht
    obtain ⟨q,hq,rfl⟩ := mem_map.mp he
    obtain ⟨i,_,hi⟩ := mem_flatMap.mp hq
    obtain ⟨d,hd,rfl⟩ := mem_map.mp hi
    rw [internalTag P valid i d ((hl i).subset hd)]
    exact (edgeOrder i).1
  · change (C.map (orient P)).map (liftE (code P)) = Bag.live (mark R) ++ I
    rw [hc,join,map_append,map_append,unmark hr]
    apply congrArg (fun z => z ++ I)
    rw [map_map,map_map]
    exact map_congr_left (fun e he => externalTag P valid e (hr.subset he))
  · apply (orient_deg P C).trans
    apply perm_iff_count.mpr
    intro x
    rw [count_append]
    change deg C x = _
    rw [degree]; omega
  · intro f u hu v hv ne
    apply Classical.byContradiction
    intro nh
    have same : ConstOn C f := by
      intro e he
      have m : orient P e ∈ C.map (orient P) := mem_map.mpr ⟨e,he,rfl⟩
      have eq : f (orient P e).1 = f (orient P e).2 :=
        Classical.byContradiction fun neq => nh ⟨_,m,neq⟩
      unfold orient at eq
      split at eq
      · exact eq
      · exact eq.symm
    exact ne (conn f same u hu v hv)

#print axioms nonham
end Cubic.Assembly
