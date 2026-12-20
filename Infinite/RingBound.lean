import RingValid
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace CubicRing
open Cubic
variable {m g : ℕ} {s t : Layer m} {ss : List (Layer m)}

private theorem parityTrace {W : Type} [DecidableEq W] {P : Piece W} {F : Edges W}
    {b : List Port} (ht : P.Trace F b) : Even b.length := by
  have h : 2 ∣ ((F.flatMap ends) ++ b.map P.port).length := by
    rw [← List.sum_toFinset_count_eq_length]
    apply Finset.dvd_sum
    intro v _
    rw [List.count_append]
    exact even_iff_two_dvd.mp (ht v)
  have eq (K : Edges W) : (K.flatMap ends).length = 2 * K.length := by
    induction K with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons,List.length_append,ih,ends,List.length_cons,List.length_nil]
      omega
  rw [List.length_append,List.length_map,eq] at h
  rw [Nat.even_iff]; omega

private theorem masks {b : List Port} (h : b.Sublist ports) (hp : Even b.length) (hn : b ≠ []) :
    b = [0,1] ∨ b = [0,2] ∨ b = [0,3] ∨ b = [1,2] ∨ b = [1,3] ∨ b = [2,3] ∨
    b = [0,1,2,3] := by
  unfold ports at h
  rw [Nat.even_iff] at hp
  rcases List.sublist_cons_iff.mp h with h1 | ⟨_,rfl,h1⟩
  all_goals rcases List.sublist_cons_iff.mp h1 with h2 | ⟨_,rfl,h2⟩
  all_goals rcases List.sublist_cons_iff.mp h2 with h3 | ⟨_,rfl,h3⟩
  all_goals rcases List.sublist_cons_iff.mp h3 with h4 | ⟨_,rfl,h4⟩
  all_goals
    rw [List.sublist_nil] at h4
    subst_vars
    simp_all

/-- Restore the missing roots to close a boundary trace. Two active
    ports use at most three edges. Four ports use exactly four. -/
private theorem traceSeal (x y : V m) (π : Port → V m) {b : List Port} (h : b.Sublist ports)
    (hp : Even b.length) (hn : b ≠ []) :
    ∃ S, S.Sublist (spokes x y π) ∧ S ≠ [] ∧ S.length ≤ 4 ∧
      (b.length = 2 → S.length ≤ 3) ∧
      ∀ v, deg S v % 2 = (b.map π).count v % 2 := by
  rcases masks h hp hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨[(x,π 0),(π 1,x)], .cons _ (.cons₂ _ (.cons₂ _ (List.nil_sublist _))),
        by simp,by simp,by simp,?_⟩
    intro v; simp only [degCons,degNil,List.map_cons,List.map_nil,List.count_cons,List.count_nil,beq_iff_eq];omega
  · refine ⟨[(x,y),(x,π 0),(y,π 2)], .cons₂ _ (.cons₂ _ (.cons _ (.cons₂ _ (List.nil_sublist _)))),
        by simp,by simp,by simp,?_⟩
    intro v; simp only [degCons,degNil,List.map_cons,List.map_nil,List.count_cons,List.count_nil,beq_iff_eq];omega
  · refine ⟨[(x,y),(x,π 0),(π 3,y)], .cons₂ _ (.cons₂ _ (.cons _ (.cons _ (.refl _)))),
        by simp,by simp,by simp,?_⟩
    intro v; simp only [degCons,degNil,List.map_cons,List.map_nil,List.count_cons,List.count_nil,beq_iff_eq];omega
  · refine ⟨[(x,y),(π 1,x),(y,π 2)], .cons₂ _ (.cons _ (.cons₂ _ (.cons₂ _ (List.nil_sublist _)))),
        by simp,by simp,by simp,?_⟩
    intro v; simp only [degCons,degNil,List.map_cons,List.map_nil,List.count_cons,List.count_nil,beq_iff_eq];omega
  · refine ⟨[(x,y),(π 1,x),(π 3,y)], .cons₂ _ (.cons _ (.cons₂ _ (.cons _ (.refl _)))),
        by simp,by simp,by simp,?_⟩
    intro v; simp only [degCons,degNil,List.map_cons,List.map_nil,List.count_cons,List.count_nil,beq_iff_eq];omega
  · refine ⟨[(y,π 2),(π 3,y)], .cons _ (.cons _ (.cons _ (.refl _))),
        by simp,by simp,by simp,?_⟩
    intro v; simp only [degCons,degNil,List.map_cons,List.map_nil,List.count_cons,List.count_nil,beq_iff_eq];omega
  · refine ⟨[(x,π 0),(π 1,x),(y,π 2),(π 3,y)], .cons _ (.refl _),
        by simp,by simp,by simp,?_⟩
    intro v; simp only [degCons,degNil,List.map_cons,List.map_nil,List.count_cons,List.count_nil,beq_iff_eq];omega

theorem ringBound (hm : 5 ≤ m) (nd : ((s::t::ss).map Prod.fst).Nodup)
    (i : Fin m) (high : High (g-1) (ring (s::t::ss))) (high2 : High g (piece s t ss i).es) :
    (piece s t ss i).Bound g := by
  refine ⟨high2,?_⟩
  intro K hk b hd hn ht
  let P := piece s t ss i
  have hlen := parityTrace ht
  have bmin : 2 ≤ b.length := by
    rw [Nat.even_iff] at hlen
    have hne := mt List.length_eq_zero_iff.mp hn
    omega
  have nonempty : 1 ≤ K.length := by
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil b hn
    have h := Nat.even_iff.mp (ht (P.port a))
    have h1 := hd.map (valid hm nd i).inj
    have hw : (b.map P.port).count (P.port a) = 1 :=
      countOne h1 (List.mem_map_of_mem ha)
    simp only [instEq] at h
    change (deg K (P.port a) + (b.map P.port).count (P.port a))%2 = 0 at h
    rw [hw] at h
    cases K with
    | nil => simp at h
    | cons a l => simp
  obtain ⟨z,perm,sub⟩ := hd.subperm (show b ⊆ ports by intro j _; fin_cases j <;> simp [ports])
  obtain ⟨S,hS,nS,lS,pS,sS⟩ := traceSeal (R s.1 i) (L s.1 i) P.port sub
    (by rw [perm.length_eq]; exact hlen) (fun he => hn (List.length_eq_zero_iff.mp (by rw [←perm.length_eq,he];rfl)))
  have closed : Closed (K ++ S) := by
    intro v
    have h := Nat.even_iff.mp (ht v)
    simp only [instEq] at h
    have h' := sS v
    rw [(perm.map P.port).count_eq] at h'
    change (deg K v + (b.map P.port).count v)%2 = 0 at h
    rw [Nat.even_iff,degApp]
    omega
  obtain ⟨T,hT,subT⟩ := (hk.append hS).subperm.trans (splitPiece hm nd i).symm.subperm
  have bound : g-1 ≤ T.length := by
    apply high T subT
    · intro v; rw [degPerm hT];exact closed _
    · intro eq; exact nS (List.append_eq_nil_iff.mp (by
        rw [←List.length_eq_zero_iff,←hT.length_eq,eq];rfl)).2
  rw [hT.length_eq,List.length_append] at bound
  refine ⟨bmin,by omega,by omega,?_⟩
  intro opt
  have z2 : z.length = 2 := by
    rw [perm.length_eq]
    rcases opt with h|h <;> exact h.length_eq
  have := pS z2
  omega
#print axioms ringBound
end CubicRing
