import RingShort
namespace CubicRing
open Cubic Equiv
variable {m : ℕ} {F : Action m} {s t : Layer m} {ss xs ys : List (Layer m)}

theorem hamPerm {A B : EL m} {vs ws : VL m} (p : A.Perm B) (q : vs.Perm ws)
    (h : Ham vs A) : Ham ws B := by
  obtain ⟨e,h,hd,hc⟩ := h
  obtain ⟨e',ep,h'⟩ := h.subperm.trans p.subperm
  refine ⟨e',h',?_,?_⟩
  · intro v
    rw [degPerm ep,hd]
    simp only [instEq]
    exact congrArg (2 * ·) (q.count_eq v)
  · intro f hf u hu v hv
    exact hc f (constPerm ep hf) u (q.mem_iff.mpr hu) v (q.mem_iff.mpr hv)

theorem rotRing (s t : Layer m) (xs ys : List (Layer m)) :
    (ring (both s xs t ys)).Perm (ring (both t ys s xs)) := by
  simp only [both,ring_eq,seg_append]
  rw [←List.append_assoc,←List.append_assoc (as := cycle m t.1)]
  exact List.perm_append_comm

theorem rotV (s t : Layer m) (xs ys : List (Layer m)) :
    (vertices (both s xs t ys)).Perm (vertices (both t ys s xs)) := by
  simp only [both,vertices_cons,vertices_app]
  rw [←List.append_assoc,←List.append_assoc (as := layerVs m t.1)]
  exact List.perm_append_comm

theorem solveBoth (hf : CutSpec F) (hm : 5 ≤ m)
    (h : Universal F xs ∨ Universal F ys) (nd : (vertices (both s xs t ys)).Nodup) (i j : Fin m) :
    Solved s xs t ys i j := by
  rcases h with h|h
  · exact longCase hf hm h nd i j
  · exact shortCase hf hm h nd i j

theorem deletions (hf : CutSpec F) (hm : 5 ≤ m)
    (h : t::ss = xs ++ ys) (un₁ : Universal F xs) (un₂ : Universal F ys)
    (nd : (vertices (s::t::ss)).Nodup) (i : Fin m) : RingDeletions s t ss i := by
  intro d hd
  have h0 : d ∈ vertices (s::t::ss) :=
    List.mem_of_mem_erase (List.mem_of_mem_erase hd)
  rw [vertices_cons,List.mem_append] at h0
  rcases h0 with h0|h0
  · have u : Universal F (t::ss) := h.symm ▸ un₁.append ys
    rcases List.mem_append.mp h0 with h0|h0
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h0
      exact sameLayer hf hm u nd i j
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h0
      exact switchHam (sameLayer hf hm u nd j i)
  · obtain ⟨q,hq,hv⟩ := List.mem_flatMap.mp h0
    obtain ⟨pre,post,eq⟩ := List.mem_iff_append.mp hq
    have u := un₁.split un₂ (h.symm.trans eq)
    rw [eq] at nd ⊢
    rcases List.mem_append.mp hv with h0|h0
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h0
      exact solveBoth hf hm u nd i j
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h0
      have hp := rotV s q pre post
      have hs := solveBoth hf hm u.symm (hp.nodup_iff.mp nd) j i
      exact hamPerm (rotRing q s post pre)
        ((hp.symm.erase _).erase _) (switchHam hs)

#print axioms deletions
end CubicRing
