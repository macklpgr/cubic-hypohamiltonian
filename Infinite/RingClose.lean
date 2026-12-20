import RingDamage
namespace CubicRing
open Cubic Equiv
variable {m : ℕ} {F : Action m} {s : Layer m} {xs : List (Layer m)}

theorem switchHam {vs : VL m} {A : EL m} {x y : V m}
    (h : Ham ((vs.erase x).erase y) A) : Ham ((vs.erase y).erase x) A := by
  rw [List.erase_comm]
  exact h

theorem allLv (s : Layer m) (xs : List (Layer m)) (i : Fin m) :
    L s.1 i ∈ vertices (s :: xs) := by
  rw [vertices_cons]
  exact List.mem_append_left _ (List.count_pos_iff.mp (by rw [layerL]; decide))
theorem allRv (s : Layer m) (xs : List (Layer m)) (i : Fin m) :
    R s.1 i ∈ vertices (s :: xs) := by
  rw [vertices_cons]
  exact List.mem_append_left _ (List.count_pos_iff.mp (by rw [layerR]; decide))

theorem ring_eq (s : Layer m) (xs : List (Layer m)) :
    ring (s::xs) = cycle m s.1 ++ seg s xs s.1 := by
  simpa only [ring,List.map_cons,List.headD_cons] using block_cons s xs s.1

theorem singleClose (hf : CutSpec F) (un : Universal F xs) (nd : (vertices (s::xs)).Nodup)
    (i j x y : Fin m)
    (h : Local s.1 [L s.1 j,R s.1 i] [(L s.1 x,R s.1 y)]) :
    Ham (((vertices (s::xs)).erase (R s.1 i)).erase (L s.1 j)) (ring (s::xs)) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨p,hp⟩ := un.strip hf (by decide : 1 ≤ 1) (by decide) s s.1 (one x) (one y)
  have z := ha.app hp.net
  rw [←ring_eq,←vertices_cons] at z
  simp only [labels1,routePairs,one,Function.Embedding.coeFn_mk,List.nil_append,
    List.cons_append,List.append_nil] at z
  apply z.ham _ _ (RLne _ _ _ _) (allRv ..) (allLv ..) nd
  · simp [or_comm]
  · intro v; simp only [degCons,degNil,List.count_cons,List.count_nil,beq_iff_eq]; omega
  · intro f hc x y hx hy; simp at hx hy; exact hx.trans hy.symm

theorem doubleClose (hf : CutSpec F) (un : Universal F xs) (nd : (vertices (s::xs)).Nodup)
    (i j x y u v : Fin m) (hu : x ≠ u) (hv : v ≠ y)
    (h : Local s.1 [L s.1 j,R s.1 i] [(L s.1 x,R s.1 y),(R s.1 v,L s.1 u)]) :
    Ham (((vertices (s::xs)).erase (R s.1 i)).erase (L s.1 j)) (ring (s::xs)) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨p,hp⟩ := un.strip hf (by decide : 1 ≤ 2) (by decide) s s.1 (two x u hu) (two v y hv)
  have z := ha.app hp.net
  rw [←ring_eq,←vertices_cons] at z
  simp [labels2,routePairs,two] at z
  apply z.ham _ _ (RLne _ _ _ _) (allRv ..) (allLv ..) nd
  · simp [or_comm]
  · intro w; simp only [degCons,degNil,List.count_cons,List.count_nil,beq_iff_eq]; omega
  · intro f hc r q hr hq; simp at hc hr hq; grind

theorem sameLayer (hf : CutSpec F) (hm : 5 ≤ m) (un : Universal F xs)
    (nd : (vertices (s::xs)).Nodup) (i j : Fin m) :
    Ham (((vertices (s::xs)).erase (R s.1 i)).erase (L s.1 j)) (ring (s::xs)) := by
  by_cases ij : i = j
  · subst j
    exact singleClose hf un nd _ _ _ _ (damageAdjacent hf hm _ i false)
  by_cases n : finRotate m i = j
  · subst j
    exact singleClose hf un nd _ _ _ _ (damageAdjacent hf hm _ i true)
  have h : j ≠ (finRotate m).symm j := by
    intro eq
    exact rNe hm j ((congrArg (finRotate m) eq).trans (apply_symm_apply _ _))
  exact doubleClose hf un nd i j _ _ _ _ (rNe hm i) h (damageBoth hf hm s.1 i j false ij n)

end CubicRing
