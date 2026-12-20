import RingVertex
namespace CubicRing
open Cubic Equiv
variable {m : ℕ}

theorem labelPerm (p : Perm (Fin m)) (g : Fin m → V m) :
    (labels fun i => g (p i)).Perm (labels g) := by
  have eq : ((List.finRange m).map p).Perm (List.finRange m) := by
    rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange m).map p.injective)
      (List.nodup_finRange m)]
    intro x
    exact ⟨fun _ => List.mem_finRange _,fun _ =>
      List.mem_map.mpr ⟨p.symm x,List.mem_finRange _,p.apply_symm_apply _⟩⟩
  simpa only [labels,List.map_map,Function.comp_def] using eq.map g

theorem sideD (t : ℕ) (b : Bool) (v : V m) :
    deg (side m t b) v = (layerVs m t).count v := by
  have h := deg_pairs (R t) (fun i => L t (shift b i)) v
  rw [(labelPerm (shift b) (L t)).count_eq,add_comm] at h
  rw [layerVs,List.count_append]
  exact h

theorem cycleD (t : ℕ) (v : V m) :
    deg (cycle m t) v = 2 * (layerVs m t).count v := by
  rw [cycle,degApp,sideD,sideD]; omega

theorem linkD (s : Layer m) (t : ℕ) (v : V m) :
    deg (link s t) v = (labels (L s.1)).count v + (labels (R t)).count v := by
  have h := deg_pairs (L s.1) (fun i => R t (s.2 i)) v
  rw [(labelPerm s.2 (R t)).count_eq] at h
  exact h

theorem blockD (ss : List (Layer m)) (t : ℕ) (v : V m) :
    deg (block ss t) v + (labels (R ((ss.map Prod.fst).headD t))).count v =
      3 * (vertices ss).count v + (labels (R t)).count v := by
  induction ss with
  | nil => simp [block,vertices]
  | cons s ss ih =>
    have he : (layerVs m s.1).count v = (labels (L s.1)).count v + (labels (R s.1)).count v :=
      List.count_append
    rw [block,degApp,degApp,cycleD,linkD,vertices_cons,List.count_append]
    simp only [List.map_cons,List.headD_cons]
    omega

theorem ringD (ss : List (Layer m)) (v : V m) :
    deg (ring ss) v = 3 * (vertices ss).count v :=
  by
    have h := blockD ss ((ss.map Prod.fst).headD 0) v
    have he : (ss.map Prod.fst).headD ((ss.map Prod.fst).headD 0) =
        (ss.map Prod.fst).headD 0 := by cases ss <;> rfl
    rw [he] at h
    exact Nat.add_right_cancel h

theorem layerIndicator (t : ℕ) (v : V m) :
    (layerVs m t).count v = if v.1 = t then 1 else 0 := by
  by_cases z : v.1=t
  · subst t
    rw [if_pos rfl]
    rcases v with ⟨a,(_|_),x⟩
    · exact layerL _ _
    · exact layerR _ _
  · rw [if_neg z]
    apply List.count_eq_zero_of_not_mem
    intro h
    rcases List.mem_append.mp h with h|h <;>
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp h <;> exact z rfl
end CubicRing
