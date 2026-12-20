import RingCover
namespace CubicRing
open Cubic Equiv
variable {m : ℕ} {s t : Layer m} {ss : List (Layer m)}
variable {F : Action m} {i x y : Fin m}

theorem trimPair (hf : CutSpec F) (un : Universal F (t :: ss))
    (hn : s.1 ∉ (t::ss).map Prod.fst) (ix : i ≠ x) (iy : i ≠ y) :
    ∃ e, Net (seg s (t::ss) s.1) (vertices (t::ss))
      [L s.1 i,L s.1 x,R s.1 y,R s.1 i] [R s.1 i,L s.1 i]
      [(remoteC s t i,R s.1 y),(L s.1 x,remoteD s t ss i)] e := by
  obtain ⟨a,ha⟩ := un.strip hf (by decide : 1 ≤ 2) (by decide) s s.1
    (two i x ix) (two y i iy.symm)
  have h := ha.net
  simp only [routePairs,labels2,List.cons_append,List.nil_append] at h
  change Net _ _ [L s.1 i,L s.1 x,R s.1 y,R s.1 i] []
      [(L s.1 i,R s.1 y),(L s.1 x,R s.1 i)] _ at h
  obtain ⟨b,hb⟩ := h.trimL hn i (by simp [ix.symm]) (by simp [ix.symm]) rfl
  simp only [rep,List.map_cons,List.map_nil,repl,ite_true,RLne,Leq,ix.symm,ite_false] at hb
  have ht : s.1 ≠ t.1 := (not_or.mp (by simpa using hn : ¬(s.1=t.1 ∨ s.1 ∈ ss.map Prod.fst))).1
  have hn' : remoteC s t i ≠ R s.1 i := fun eq => ht (congrArg Prod.fst eq).symm
  obtain ⟨e,he⟩ := hb.trimR hn i (by simp [hn',iy.symm])
    (by simp [iy.symm]) (by simp)
  exact ⟨e,by simpa only [rep,List.map_cons,List.map_nil,repl,ite_true,hn',Req,iy.symm,
      LRne,ite_false] using he⟩

theorem rp0 (s t a : Layer m) (i : Fin m) :
    rootPort s t a i 0 = L s.1 (finRotate m i) := rfl
theorem rp1 (s t a : Layer m) (i : Fin m) :
    rootPort s t a i 1 = L a.1 (a.2.symm i) := rfl
theorem rp2 (s t a : Layer m) (i : Fin m) :
    rootPort s t a i 2 = R t.1 (s.2 i) := rfl
theorem rp3 (s t a : Layer m) (i : Fin m) :
    rootPort s t a i 3 = R s.1 ((finRotate m).symm i) := rfl

macro "close_piece" : tactic => `(tactic|
  (· simp <;> grind
   · intro z
     simp only [List.cons_append,List.nil_append,degCons,degNil,List.count_cons,
        List.count_nil,beq_iff_eq,pins,ends,List.flatMap_cons,List.flatMap_nil,List.map_cons,
        List.map_nil,rp0,rp1,rp2,rp3,remoteC,remoteD]
     omega
   · intro f hf
     simp only [List.cons_append,List.nil_append,sameCons,sameNil,and_true,
        List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,reachCons,reachNil,or_false,
        pins,ends,List.flatMap_cons,List.flatMap_nil,List.mem_cons,rp0,rp1,rp2,rp3,
        remoteC,remoteD] at hf ⊢
     simp [rp0,rp1,rp2,rp3] <;> grind))

variable (hf : CutSpec F) (hm : 5 ≤ m)
    (un : Universal F (t :: ss)) (hn : s.1 ∉ (t::ss).map Prod.fst)
    (nd : (vertices (s::t::ss)).Nodup)
include hf hm un hn nd

theorem path02 (i : Fin m) : Cov s t ss i [(0,2)] := by
  obtain ⟨a,ha⟩ := damageAdjacent hf hm s.1 i false
  change Net _ _ _ [L s.1 i,R s.1 i]
    [(L s.1 (finRotate m i),R s.1 ((finRotate m).symm i))] _ at ha
  obtain ⟨b,hb⟩ := un.strip hf (by decide : 1 ≤ 1) (by decide) s s.1
    (one i) (one ((finRotate m).symm i))
  have h := hb.net
  simp only [routePairs,labels1,List.cons_append,List.nil_append] at h
  change Net _ _ [L s.1 i,R s.1 ((finRotate m).symm i)] []
      [(L s.1 i,R s.1 ((finRotate m).symm i))] _ at h
  obtain ⟨e,he⟩ := h.trimL hn i (by simp) (by simp) rfl
  simp only [rep,List.map_cons,List.map_nil,repl,RLne,ite_true,ite_false] at he
  apply (glueRoot ha he).cover nd
  close_piece
theorem path13 (i : Fin m) : Cov s t ss i [(1,3)] := by
  obtain ⟨a,ha⟩ := damageAdjacent hf hm s.1 i false
  change Net _ _ _ [L s.1 i,R s.1 i]
    [(L s.1 (finRotate m i),R s.1 ((finRotate m).symm i))] _ at ha
  obtain ⟨b,hb⟩ := un.strip hf (by decide : 1 ≤ 1) (by decide) s s.1
    (one (finRotate m i)) (one i)
  have h := hb.net
  simp only [routePairs,labels1,List.cons_append,List.nil_append] at h
  change Net _ _ [L s.1 (finRotate m i),R s.1 i] []
      [(L s.1 (finRotate m i),R s.1 i)] _ at h
  obtain ⟨e,he⟩ := h.trimR hn i (by simp) (by simp) rfl
  simp only [rep,List.map_cons,List.map_nil,repl,LRne,ite_true,ite_false] at he
  apply (glueRoot ha he).cover nd
  close_piece

theorem path12 (i : Fin m) : Cov s t ss i [(1,2)] := by
  obtain ⟨a,ha⟩ := damageAdjacent hf hm s.1 i false
  change Net _ _ _ [L s.1 i,R s.1 i]
    [(L s.1 (finRotate m i),R s.1 ((finRotate m).symm i))] _ at ha
  obtain ⟨b,hb⟩ := trimPair hf un hn (rNe hm i).symm (pNe hm i)
  apply (glueRoot ha hb).cover nd
  close_piece

omit hn in
theorem path03 (i : Fin m) : Cov s t ss i [(0,3)] := by
  let z := finRotate m i
  obtain ⟨a,ha⟩ := twin hf hm s.1 (rNe hm i).symm
  obtain ⟨b,hb⟩ := un.strip hf (by decide : 1 ≤ 1) (by decide) s s.1 (one z) (one z)
  have h := hb.net
  simp only [routePairs,labels1,List.cons_append,List.nil_append] at h
  change Net _ _ [L s.1 z,R s.1 z] [] [(L s.1 z,R s.1 z)] _ at h
  dsimp only [z] at h
  apply (glueRoot ha h).cover nd
  close_piece

theorem same (i : Fin m) : Cov s t ss i [(0,1),(2,3)] := by
  obtain ⟨a,ha⟩ := twin hf hm s.1 (rNe hm i).symm
  obtain ⟨b,hb⟩ := trimPair hf un hn (rNe hm i).symm (rNe hm i).symm
  apply (glueRoot ha hb).cover nd
  close_piece

theorem cross (i : Fin m) : Cov s t ss i [(0,2),(1,3)] := by
  obtain ⟨p,hi,hj,_,_⟩ := escape hm i ((finRotate m).symm i) i i
  have hp : i ≠ finRotate m p := by
    intro eq
    exact hj ((finRotate m).eq_symm_apply.mpr eq.symm)
  obtain ⟨a,ha⟩ := reversedTwin hf hm s.1 hi.symm hj.symm
  obtain ⟨b,hb⟩ := trimPair hf un hn hp hi.symm
  apply (glueRoot ha hb).cover nd
  close_piece

theorem intact (i : Fin m) (a b : Port) (x : Cubic.side a = false) (y : Cubic.side b = true) :
    Cov s t ss i [(a,b)] := by
  have h0 : a=0 ∨ a=1 := by fin_cases a <;> simp_all [Cubic.side]
  have h1 : b=2 ∨ b=3 := by fin_cases b <;> simp_all [Cubic.side]
  rcases h0 with rfl|rfl <;> rcases h1 with rfl|rfl
  · exact path02 hf hm un hn nd i
  · exact path03 hf hm un nd i
  · exact path12 hf hm un hn nd i
  · exact path13 hf hm un hn nd i

#print axioms intact
#print axioms same
#print axioms cross
end CubicRing
