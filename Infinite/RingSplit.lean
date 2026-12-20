import RingIntact
namespace CubicRing
open Cubic Equiv
variable {m : ℕ} {s t : Layer m} {ss : List (Layer m)} {i : Fin m}

def spokes (x y : V m) (π : Port → V m) : EL m :=
  [(x,y),(x,π 0),(π 1,x),(y,π 2),(π 3,y)]

theorem inbound (s : Layer m) (ss : List (Layer m)) (t : ℕ) (i : Fin m) :
    (L (ss.getLastD s).1 ((ss.getLastD s).2.symm i),R t i) ∈ seg s ss t := by
  induction ss generalizing s with
  | nil =>
    rw [seg_nil]
    exact List.mem_map.mpr ⟨s.2.symm i,List.mem_finRange _,by simp⟩
  | cons a ss ih =>
    have l : (a::ss).getLastD s = ss.getLastD a := by cases ss <;> rfl
    rw [seg_cons,l]
    exact List.mem_append_right _ (List.mem_append_right _ (ih a))

theorem spokes_mem (s t : Layer m) (ss : List (Layer m)) (i : Fin m) :
    spokes (R s.1 i) (L s.1 i) (piece s t ss i).port ⊆ ring (s::t::ss) := by
  rw [ring_eq]
  have a (x : Fin m) (b : Bool) :
      (R s.1 x,L s.1 (shift b x)) ∈ cycle m s.1 ++ seg s (t::ss) s.1 := by
    apply List.mem_append_left
    have hb : (R s.1 x,L s.1 (shift b x)) ∈ side m s.1 b :=
      List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩
    cases b
    · exact List.mem_append_left _ hb
    · exact List.mem_append_right _ hb
  intro e he
  simp only [spokes,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl
  · exact a i false
  · exact a i true
  · have h := inbound s (t::ss) s.1 i
    have l : (t::ss).getLastD s = ss.getLastD t := by cases ss <;> rfl
    rw [l] at h
    exact List.mem_append_right _ h
  · apply List.mem_append_right
    rw [seg_cons]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  · have z := a ((finRotate m).symm i) true
    simp only [shift,ite_true,apply_symm_apply] at z
    exact z

theorem lastMember (t : Layer m) (ss : List (Layer m)) : ss.getLastD t ∈ t::ss := by
  induction ss generalizing t with
  | nil => exact List.mem_cons_self
  | cons a ss ih =>
    have he : (a::ss).getLastD t = ss.getLastD a := by cases ss <;> rfl
    rw [he]; exact List.mem_cons_of_mem _ (ih a)

theorem nearPorts (hm : 5 ≤ m) (hn : s.1 ∉ (t::ss).map Prod.fst) (i : Fin m) :
    ∀ j, (piece s t ss i).port j ≠ R s.1 i ∧ (piece s t ss i).port j ≠ L s.1 i := by
  have n : s.1 ≠ t.1 := fun h => hn (List.mem_map.mpr ⟨t,List.mem_cons_self,h.symm⟩)
  have l := lastMember t ss
  have e : (ss.getLastD t).1 ≠ s.1 := fun h => hn (List.mem_map.mpr ⟨_,l,h⟩)
  intro j
  change rootPort _ _ _ _ j ≠ _ ∧ rootPort _ _ _ _ j ≠ _
  fin_cases j
  · exact ⟨LRne _ _ _ _,fun h => rNe hm i (congrArg (fun w : V m => w.2.2) h)⟩
  · exact ⟨LRne _ _ _ _,fun h => e (congrArg (fun v : V m => v.1) h)⟩
  · exact ⟨fun h => n (congrArg Prod.fst h).symm,RLne _ _ _ _⟩
  · exact ⟨fun h => pNe hm i (congrArg (fun w : V m => w.2.2) h.symm),RLne _ _ _ _⟩

theorem ringSplit (hm : 5 ≤ m) (hn : s.1 ∉ (t::ss).map Prod.fst)
    (nd : (vertices (s::t::ss)).Nodup)
    (dc : ∀ v, deg (ring (s::t::ss)) v = 3 * (vertices (s::t::ss)).count v)
    (i : Fin m) :
    (ring (s::t::ss)).Perm ((piece s t ss i).es ++
      spokes (R s.1 i) (L s.1 i) (piece s t ss i).port) := by
  let x := R s.1 i
  let y := L s.1 i
  let π := (piece s t ss i).port
  have r : x ≠ y := RLne _ _ _ _
  have n : ∀ j, π j ≠ x ∧ π j ≠ y := nearPorts hm hn i
  have sp : (spokes x y π).Nodup := by
    have h0 := n 0; have h1 := n 1; have h2 := n 2; have h3 := n 3
    simp only [spokes,List.nodup_cons,List.mem_cons,List.not_mem_nil,
      List.nodup_nil,Prod.mk.injEq]
    grind
  obtain ⟨u,pu,su⟩ := List.subperm_iff.mp (sp.subperm (spokes_mem s t ss i))
  obtain ⟨v,pv⟩ := su.exists_perm_append
  have perm := pu.symm.trans (pv.trans List.perm_append_comm)
  have dx : deg v x = 0 := by
    have e := degPerm perm x
    rw [dc, countOne nd (allRv ..),degApp] at e
    simp [spokes,r.symm,(n 0).1,(n 1).1,(n 2).1,(n 3).1] at e
    omega
  have dy : deg v y = 0 := by
    have e := degPerm perm y
    rw [dc, countOne nd (allLv ..),degApp] at e
    simp [spokes,r,(n 0).2,(n 1).2,(n 2).2,(n 3).2] at e
    omega
  have fv : remove x y v = v := by
    apply List.filter_eq_self.mpr
    intro a ha
    exact decide_eq_true ⟨(noIncident dx a ha).1,(noIncident dx a ha).2,
      (noIncident dy a ha).1,(noIncident dy a ha).2⟩
  have fs : remove x y (spokes x y π) = [] := by simp [spokes,remove]
  have p : (piece s t ss i).es.Perm v := by
    have h' : (remove x y (ring (s::t::ss))).Perm (remove x y (v ++ spokes x y π)) :=
      perm.filter _
    have h0 : remove x y (v ++ spokes x y π) = remove x y v ++ remove x y (spokes x y π) :=
      List.filter_append _ _
    rw [h0, fv, fs,List.append_nil] at h'
    exact h'
  exact perm.trans (p.symm.append_right _)
end CubicRing
