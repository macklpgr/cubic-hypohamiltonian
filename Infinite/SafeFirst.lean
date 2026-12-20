import LeadContracts
import SafePrescribed

/-! Complete the planted link. Swapping 1 with d fixes 0 and supplies
both prescribed pairs. The unused indices receive a safe matching. -/
namespace CubicRing
open Cubic CubicSafe Equiv

private theorem degree_on_ranges {W : Type} [DecidableEq W] {m : ℕ}
    (l r : Fin m ↪ W) (p : Equiv.Perm (Fin m)) (v : W) :
    deg (matching l r p) v = (if v ∈ (List.finRange m).map l then 1 else 0) +
      (if v ∈ (List.finRange m).map r then 1 else 0) := by
  rw [deg_matching, ((List.nodup_finRange m).map l.injective).count,
    ((List.nodup_finRange m).map r.injective).count]

private theorem side_degree (m t : ℕ) (b : Bool) (v : V m) :
    deg (side m t b) v = if v.1 = t then 1 else 0 := by
  let l : Fin m ↪ V m := ⟨L t, fun i j h => by simpa [L] using h⟩
  let r : Fin m ↪ V m := ⟨R t, fun i j h => by simpa [R] using h⟩
  refine (degree_on_ranges r l (shift b) v).trans ?_
  rcases v with ⟨a,z,i⟩
  cases z <;> simp [l,r,L,R,List.mem_map,eq_comm]

theorem deg_flat_cycles (m t : ℕ) (v : V m) :
    deg ((List.range t).flatMap (cycle m)) v = if v.1 < t then 2 else 0 := by
  have app (A B : Edges (V m)) : deg (A ++ B) v = deg A v + deg B v := by
    simp only [deg, List.flatMap_append, List.count_append]
  induction t with
  | zero => simp [deg]
  | succ t ih =>
    have he : (List.range (t+1)).flatMap (cycle m) =
        (List.range t).flatMap (cycle m) ++ cycle m t := by
      simp [List.range_succ]
    rw [he, show cycle m t = side m t false ++ side m t true from rfl,
      app,app,ih,side_degree,side_degree]
    split_ifs <;> omega

/-- The first link contains the prescribed pairs 0 ↦ 0 and 1 ↦ d.
The residual edge list is safe relative to all bare layers and those pairs. -/
theorem firstLink {m t d g : ℕ} [NeZero m]
    (hd : 1 ≤ d) (_ht : 3 ≤ t) (hm : 2*d+8 ≤ m)
    (_hg : 4 ≤ g) (hw : 1024*2^g ≤ m) : FirstLink m t d g := by
  have hb (x) : deg ((List.range t).flatMap (cycle m)) x ≤ 2 := by
    rw [deg_flat_cycles]
    split <;> decide
  let l : Fin m ↪ V m := ⟨L 0, fun i j h => by simpa [L] using h⟩
  let r : Fin m ↪ V m := ⟨R 1, fun i j h => by simpa [R] using h⟩
  have hdis : ∀ i j, l i ≠ r j := by simp [l,r,L,R]
  have h10 : (1 : Fin m) ≠ 0 := by
    intro e
    have h := congrArg Fin.val e
    have h1 : (1 : Fin m).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < m)
    rw [h1,Fin.val_zero] at h
    contradiction
  have h0d : (0 : Fin m) ≠ Fin.ofNat m d := by
    intro e
    have h := congrArg Fin.val e
    rw [Fin.val_zero,Fin.val_ofNat,Nat.mod_eq_of_lt (by omega : d < m)] at h
    omega
  let q := swap (1 : Fin m) (Fin.ofNat m d)
  have h0 : q 0 = 0 := swap_apply_of_ne_of_ne h10.symm h0d
  have h1 : q 1 = Fin.ofNat m d := swap_apply_left _ _
  let s := ((List.finRange m).erase 0).erase 1
  have hm0 : (0 : Fin m) ∈ List.finRange m := List.mem_finRange _
  have hm1 : (1 : Fin m) ∈ (List.finRange m).erase 0 :=
    (List.mem_erase_of_ne h10).mpr (List.mem_finRange _)
  have hpart : (List.finRange m).Perm ([0,1] ++ s) :=
    (List.perm_cons_erase hm0).trans ((List.perm_cons_erase hm1).cons 0)
  have hlen : 2 * (3 * 2^g) < s.length := by
    have he := hpart.length_eq
    simp only [List.length_finRange, List.length_append, List.length_cons, List.length_nil] at he
    have := Nat.two_pow_pos g
    omega
  obtain ⟨p,M,hfix,hperm,hs⟩ := complete_prescribed (bare m t) l r q [0,1] s hpart hlen
    (fun x => (hb x).trans (by decide)) (fun _ => hb _) (fun _ => hb _) hdis
  have he : pairs l r q [0,1] = planted m d := by
    simp only [pairs, List.map_cons, List.map_nil, h0,h1]
    rfl
  rw [he] at hperm hs
  exact ⟨p,M,(hfix 0 (by simp)).trans h0,(hfix 1 (by simp)).trans h1,hperm,hs⟩

end CubicRing
