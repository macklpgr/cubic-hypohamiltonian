import RingDeletion
namespace CubicRing
open Cubic Equiv
variable {m : ℕ} {s t : Layer m} {ss xs : List (Layer m)} {p d : V m} {i : Fin m}

theorem offCycle (h : (p,d) ∈ cycle m t.1) : p.1 = t.1 ∧ d.1 = t.1 := by
  rcases List.mem_append.mp h with e|e
  · obtain ⟨x,_,he⟩ := List.mem_map.mp e
    simp only [Prod.mk.injEq] at he; rw [←he.1,←he.2]; exact ⟨rfl,rfl⟩
  · obtain ⟨x,_,he⟩ := List.mem_map.mp e
    simp only [Prod.mk.injEq] at he; rw [←he.1,←he.2]; exact ⟨rfl,rfl⟩

theorem boundary (hn : s.1 ∉ (xs.map Prod.fst)) (h : (p,d) ∈ seg t xs s.1) :
    (p.1 = s.1 → t.1 = s.1 ∧ ∃ j, p = L t.1 j ∧ d = R ((xs.map Prod.fst).headD s.1) (t.2 j)) ∧
    (d.1 = s.1 → ∃ j, d = R s.1 j ∧
      p = L (xs.getLastD t).1 ((xs.getLastD t).2.symm j)) := by
  induction xs generalizing t with
  | nil =>
    rw [seg_nil] at h
    obtain ⟨x,_,he⟩ := List.mem_map.mp h
    change (L t.1 x,R s.1 (t.2 x)) = (p,d) at he
    rw [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    exact ⟨fun h => ⟨h,x,rfl,rfl⟩,fun _ => ⟨_,rfl,by simp⟩⟩
  | cons a xs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at hn
    rw [seg_cons] at h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨x,_,he⟩ := List.mem_map.mp h
      change (L t.1 x,R a.1 (t.2 x)) = (p,d) at he
      rw [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact ⟨fun h => ⟨h,x,rfl,rfl⟩,fun h => False.elim (hn.1 h.symm)⟩
    rcases List.mem_append.mp h with h|h
    · obtain ⟨hp,hd⟩ := offCycle (t:=a) h
      exact ⟨fun e => False.elim (hn.1 (e.symm.trans hp)),
        fun e => False.elim (hn.1 (e.symm.trans hd))⟩
    obtain ⟨l,r⟩ := ih hn.2 h
    refine ⟨fun e => False.elim (hn.1 (l e).1.symm),?_⟩
    have last : (a::xs).getLastD t = xs.getLastD a := by cases xs <;> rfl
    rw [last]
    exact r

theorem outside (hn : s.1 ∉ (xs.map Prod.fst)) (i : Fin m) :
    (vertices xs).count (L s.1 i) = 0 ∧ (vertices xs).count (R s.1 i) = 0 := by
  have no : ∀ v ∈ vertices xs, v.1 ≠ s.1 := by
    intro v hv he
    obtain ⟨a,ha,av⟩ := List.mem_flatMap.mp hv
    apply hn
    refine List.mem_map.mpr ⟨a,ha,?_⟩
    rcases List.mem_append.mp av with av|av <;>
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp av <;> exact he
  exact ⟨List.count_eq_zero_of_not_mem (fun h => no _ h rfl),
    List.count_eq_zero_of_not_mem (fun h => no _ h rfl)⟩

abbrev remoteC (s t : Layer m) (i : Fin m) := R t.1 (s.2 i)
abbrev remoteD (_s t : Layer m) (ss : List (Layer m)) (i : Fin m) :=
  L (ss.getLastD t).1 ((ss.getLastD t).2.symm i)

variable {P e : EL m} {c holes : VL m}

theorem Net.trimL (h : Net (seg s (t::ss) s.1) (vertices (t::ss)) c holes P e)
    (hn : s.1 ∉ (t::ss).map Prod.fst) (i : Fin m)
    (hp : deg P (L s.1 i) = 1) (hc : c.count (L s.1 i) = 1)
    (hd : holes.count (L s.1 i) = 0) :
    ∃ e', Net (seg s (t::ss) s.1) (vertices (t::ss)) c (L s.1 i::holes)
       (rep (L s.1 i) (remoteC s t i) P) e' := by
  have hv := (outside hn i).1
  have de : deg e (L s.1 i) = 1 := by
    have := h.dd (L s.1 i)
    omega
  obtain ⟨⟨p,d⟩,he,hd⟩ := deg1edge de
  obtain ⟨a,b⟩ := boundary hn (h.sub.subset he)
  have ed : (L s.1 i,remoteC s t i) ∈ e := by
    rcases hd with heq|heq
    · change p = L s.1 i at heq
      subst p
      obtain ⟨_,j,hj,rfl⟩ := a rfl
      rw [Leq] at hj
      subst j
      exact he
    · change d = L s.1 i at heq
      subst d
      obtain ⟨j,hj,_⟩ := b rfl
      exact False.elim (LRne _ _ _ _ hj)
  obtain ⟨e',he',_⟩ := h.peel _ _ (LRne _ _ _ _) de hp (Or.inl ed)
  exact ⟨e',he'⟩

theorem Net.trimR (h : Net (seg s (t::ss) s.1) (vertices (t::ss)) c holes P e)
    (hn : s.1 ∉ (t::ss).map Prod.fst) (i : Fin m)
    (hp : deg P (R s.1 i) = 1) (hc : c.count (R s.1 i) = 1)
    (hd : holes.count (R s.1 i) = 0) :
    ∃ e', Net (seg s (t::ss) s.1) (vertices (t::ss)) c (R s.1 i::holes)
       (rep (R s.1 i) (remoteD s t ss i) P) e' := by
  have hv := (outside hn i).2
  have de : deg e (R s.1 i) = 1 := by
    have := h.dd (R s.1 i)
    omega
  obtain ⟨⟨p,d⟩,he,hd⟩ := deg1edge de
  obtain ⟨a,b⟩ := boundary hn (h.sub.subset he)
  have ed : (remoteD s t ss i,R s.1 i) ∈ e := by
    rcases hd with heq|heq
    · change p = R s.1 i at heq
      subst p
      obtain ⟨_,j,hj,_⟩ := a rfl
      exact False.elim (RLne _ _ _ _ hj)
    · change d = R s.1 i at heq
      subst d
      obtain ⟨j,hj,rfl⟩ := b rfl
      rw [Req] at hj
      subst j
      have last : (t::ss).getLastD s = ss.getLastD t := by cases ss <;> rfl
      rw [last] at he
      exact he
  obtain ⟨e',he',_⟩ := h.peel _ _ (RLne _ _ _ _) de hp (Or.inr ed)
  exact ⟨e',he'⟩
end CubicRing
