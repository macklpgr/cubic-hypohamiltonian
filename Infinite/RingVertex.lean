import RingSplit
namespace CubicRing
open Cubic Equiv
variable {m : ℕ} {s t : Layer m} {ss : List (Layer m)} {i : Fin m}

theorem allDistinct (nd : (ss.map Prod.fst).Nodup) : (vertices ss).Nodup := by
  induction ss with
  | nil => simp [vertices]
  | cons s ss ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rw [vertices_cons,List.nodup_append']
    refine ⟨?_,ih nd.2,?_⟩
    · rw [layerVs,List.nodup_append]
      refine ⟨(List.nodup_finRange m).map (fun _ _ h => (Leq ..).mp h),
        (List.nodup_finRange m).map (fun _ _ h => (Req ..).mp h),?_⟩
      intro x hx y hy
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
      exact LRne _ _ _ _
    · apply List.disjoint_left.mpr
      intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
        exact List.count_eq_zero.mp (outside nd.1 j).1
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
        exact List.count_eq_zero.mp (outside nd.1 j).2

theorem sizeAll (ss : List (Layer m)) : (vertices ss).length = 2*m*ss.length := by
  induction ss with
  | nil => simp [vertices]
  | cons a ss ih =>
    rw [vertices_cons,List.length_append,ih,List.length_cons,Nat.mul_succ]
    simp only [layerVs,List.length_append,List.length_map,List.length_finRange]
    omega

theorem ports_in (hm : 5 ≤ m) (nd : ((s::t::ss).map Prod.fst).Nodup) (i : Fin m) :
    ∀ j, (piece s t ss i).port j ∈ (piece s t ss i).vs := by
  have all := allDistinct nd
  have hn := (List.nodup_cons.mp nd).1
  intro j
  obtain ⟨r,l⟩ := nearPorts hm hn i j
  apply ((all.erase _).mem_erase_iff).mpr
  refine ⟨l,all.mem_erase_iff.mpr ⟨r,?_⟩⟩
  fin_cases j
  · exact allLv s _ _
  · rw [vertices_cons]
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨_,lastMember t ss,List.mem_append_left _ (List.mem_map.mpr
      ⟨(ss.getLastD t).2.symm i,List.mem_finRange _,rfl⟩)⟩
  · rw [vertices_cons]
    exact List.mem_append_right _ (allRv t ss (s.2 i))
  · exact allRv s _ _

theorem ports_distinct (hn : s.1 ∉ (t::ss).map Prod.fst) (i : Fin m) :
    Function.Injective (piece s t ss i).port := by
  have a : s.1 ≠ t.1 := fun h => hn (List.mem_map.mpr ⟨t,List.mem_cons_self,h.symm⟩)
  have b : s.1 ≠ (ss.getLastD t).1 := fun h =>
    hn (List.mem_map.mpr ⟨_,lastMember t ss,h.symm⟩)
  intro j k h
  change rootPort s t (ss.getLastD t) i j = rootPort s t (ss.getLastD t) i k at h
  fin_cases j <;> fin_cases k <;>
    first
    | rfl
    | exact False.elim (a (congrArg (fun v : V m => v.1) h))
    | exact False.elim (a (congrArg (fun v : V m => v.1) h.symm))
    | exact False.elim (b (congrArg (fun v : V m => v.1) h))
    | exact False.elim (b (congrArg (fun v : V m => v.1) h.symm))
    | exact False.elim (Bool.noConfusion (show true=false from congrArg (fun v : V m => v.2.1) h))
    | exact False.elim (Bool.noConfusion (show false=true from congrArg (fun v : V m => v.2.1) h))

theorem pieceLength (s t : Layer m) (ss : List (Layer m)) (i : Fin m) :
    (piece s t ss i).vs.length = 2*m*(s::t::ss).length - 2 := by
  have hh := allLv s (t::ss) i
  have hz : L s.1 i ∈ (vertices (s::t::ss)).erase (R s.1 i) := by
    rw [←List.count_pos_iff,List.count_erase]
    simpa only [beq_iff_eq,RLne,ite_false,Nat.sub_zero] using
      (show 0 < (vertices (s::t::ss)).count (L s.1 i) -
          (if R s.1 i == L s.1 i then 1 else 0) by
        rw [if_neg (by simp)]
        exact List.count_pos_iff.mpr hh)
  change (((vertices (s::t::ss)).erase (R s.1 i)).erase (L s.1 i)).length = _
  rw [List.length_erase_of_mem hz,List.length_erase_of_mem (allRv ..),sizeAll]
  omega

theorem colourCount (ss : List (Layer m)) :
    ((vertices ss).map (fun v => v.2.1)).count false =
      ((vertices ss).map (fun v => v.2.1)).count true := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [vertices_cons,List.map_append,List.count_append,ih]
    simp [layerVs,L,R,List.map_map,Function.comp_def,List.map_const',List.count_replicate]

theorem balanced (s t : Layer m) (ss : List (Layer m)) (i : Fin m) :
    ((piece s t ss i).vs.map (piece s t ss i).col).count false =
    ((piece s t ss i).vs.map (piece s t ss i).col).count true := by
  let x := R s.1 i
  let y := L s.1 i
  let vs := vertices (s::t::ss)
  have hy : y ∈ vs.erase x := by
    rw [←List.count_pos_iff,List.count_erase,if_neg (by simp [x,y])]
    exact List.count_pos_iff.mpr (allLv ..)
  have h := (List.perm_cons_erase (allRv s (t::ss) i)).trans
    (.cons _ (List.perm_cons_erase hy))
  have cp := h.map (fun v => v.2.1)
  have hh := colourCount (s::t::ss)
  rw [cp.count_eq,cp.count_eq] at hh
  simp only [List.map_cons,List.count_cons,beq_iff_eq] at hh
  change ((List.map (fun v : V m => v.2.1) ((vs.erase x).erase y)).count false =
    (List.map (fun v : V m => v.2.1) ((vs.erase x).erase y)).count true)
  simp [y,R,L] at hh
  exact hh

theorem bipRing (ss : List (Layer m)) (e : E m) (he : e ∈ ring ss) : e.1.2.1 ≠ e.2.2.1 := by
  unfold ring at he
  generalize (List.map Prod.fst ss).headD 0 = t at he
  induction ss with
  | nil => simp [block] at he
  | cons s ss ih =>
    rw [block] at he
    rcases List.mem_append.mp he with he|he
    · rcases List.mem_append.mp he with he|he
      · rcases List.mem_append.mp he with he|he <;>
          obtain ⟨j,_,rfl⟩ := List.mem_map.mp he <;> simp [L,R]
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
        simp [L,R]
    · exact ih he
end CubicRing
