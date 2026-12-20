import Strips
import SafeFirst
import RingDegree
import Cuts

/- Build a ring one link at a time. All layer cycles are present from the
start. In the first link two edges are prescribed. Subsequent safe links
preserve every lower bound on short even selections, also after a fixed
vertex deletion. -/
namespace CubicRing
open Cubic Equiv
variable {m t g : ℕ}

def target (t j : ℕ) := if j + 1 < t then j + 1 else 0

def added (t : ℕ) (s : Layer m) := link s (target t s.1)
def stage (t : ℕ) (ls : History m) := bare m t ++ ls.flatMap (added t)

private theorem snoc (ls : History m) (s : Layer m) :
    stage t (ls ++ [s]) = stage t ls ++ added t s := by simp [stage]

/-- The old graph is retained, and every short closed selection was already
present. Neither statement needs the edge occurrences to retain their order. -/
structure Preserves (g : ℕ) (A B : List (E m)) : Prop where
  sub : A.Subperm B
  small : ∀ C : List (E m), C.Sublist B → Closed C → C.length < g → C.Subperm A

namespace Preserves
variable {A B D : List (E m)}
theorem of_safe (h : CubicSafe.Safe g A B) : Preserves g A (A ++ B) :=
  ⟨(List.sublist_append_left A B).subperm,fun _ hc c n => (h.sublist hc c n).subperm⟩

theorem of_perm (g : ℕ) (h : A.Perm B) : Preserves g A B :=
  ⟨h.subperm,fun _ s _ _ => s.subperm.trans h.symm.subperm⟩

theorem trans (h : Preserves g A B) (j : Preserves g B D) : Preserves g A D := by
  refine ⟨h.sub.trans j.sub,?_⟩
  intro C hc cl lt
  obtain ⟨C',p,s⟩ := j.small _ hc cl lt
  have cl' : Closed C' := fun v => by rw [degPerm p]; exact cl v
  exact p.symm.subperm.trans (h.small _ s cl' (p.length_eq.trans_lt lt))

theorem high (h : Preserves g A B) {k : ℕ} (hk : k ≤ g) (lo : High k A) : High k B := by
  intro C hc cl ne
  by_contra! lt
  obtain ⟨C',p,s⟩ := h.small C hc cl (lt.trans_le hk)
  apply lt.not_ge
  rw [← p.length_eq]
  exact lo C' s (fun v => by rw [degPerm p]; exact cl v) (fun hz => ne (List.eq_nil_of_length_eq_zero (by rw [← p.length_eq,hz]; rfl)))

theorem restrict (h : Preserves g A B) (f : E m → Bool) :
    Preserves g (A.filter f) (B.filter f) := by
  refine ⟨List.Subperm.filter f h.sub,?_⟩
  intro C hc cl lt
  have heq : C.filter f = C := List.filter_eq_self.mpr fun e he => (List.mem_filter.mp (hc.subset he)).2
  have h' := List.Subperm.filter f (h.small C (hc.trans List.filter_sublist) cl lt)
  rwa [heq] at h'
end Preserves

structure Free (t j : ℕ) (A : List (E m)) : Prop where
  deg3 : ∀ v, deg A v ≤ 3
  left : ∀ a, j ≤ a → a < t → ∀ i, deg A (L a i) ≤ 2
  right : ∀ a, j ≤ a → a < t → ∀ i, deg A (R (target t a) i) ≤ 2

private def lmap (m a : ℕ) : Fin m ↪ V m := ⟨L a, fun _ _ h => by simpa [L] using h⟩
private def rmap (m a : ℕ) : Fin m ↪ V m := ⟨R a, fun _ _ h => by simpa [R] using h⟩
private theorem apart (a b : ℕ) : ∀ i j, lmap m a i ≠ rmap m b j := by simp [lmap,rmap,L,R]

theorem Free.add {j : ℕ} {A : List (E m)} (h : Free t j A) (hj : j < t) (p : Perm (Fin m)) :
    Free t (j+1) (A ++ added t (j,p)) := by
  refine ⟨CubicSafe.subcubic_pairs (lmap m j) (rmap m (target t j)) p
    (List.nodup_finRange m) h.deg3 (h.left _ le_rfl hj) (h.right _ le_rfl hj) (apart _ _),?_,?_⟩
  · intro a ja at' i
    have ne : j ≠ a := by omega
    have eq : deg (added t (j,p)) (L a i) = 0 := by
      rw [added,linkD]
      rw [Nat.add_eq_zero_iff,List.count_eq_zero,List.count_eq_zero]
      simp [labels,L,R,ne]
    rw [degApp,eq,Nat.add_zero]
    exact h.left _ (by omega) at' _
  · intro a ja at' i
    have ne : target t j ≠ target t a := by unfold target; split_ifs <;> omega
    have eq : deg (added t (j,p)) (R (target t a) i) = 0 := by
      rw [added,linkD]
      rw [Nat.add_eq_zero_iff,List.count_eq_zero,List.count_eq_zero]
      simp [labels,L,R,ne]
    rw [degApp,eq,Nat.add_zero]
    exact h.right _ (by omega) at' _

structure Ready (t g : ℕ) (base : List (E m)) (ls : History m) : Prop where
  order : ls.map Prod.fst = List.range ls.length
  free : Free t ls.length (stage t ls)
  history : Preserves g base (stage t ls)

theorem grow {B : List (E m)} (hg : 4 ≤ g) (hm : 1024*2^g ≤ m) :
    Extends g t (Ready t g B) := by
  intro ls r hlt
  obtain ⟨F,ne,sw,safe⟩ := CubicSafe.exists_safe_strong (stage t ls)
    (lmap m ls.length) (rmap m (target t ls.length)) hg (by omega)
    r.free.deg3 (r.free.left _ le_rfl hlt) (r.free.right _ le_rfl hlt) (apart _ _)
  refine ⟨F,ne,sw,?_⟩
  intro p hp
  constructor
  · simp [r.order,List.range_succ]
  · rw [snoc,List.length_append]
    exact r.free.add hlt p
  · rw [snoc]
    exact r.history.trans (.of_safe (safe p hp))

theorem start_ready {d : ℕ} [NeZero m] (ht : 3 ≤ t) (first : FirstLink m t d g) :
    ∃ s : Layer m, s.1 = 0 ∧ s.2 0 = 0 ∧ Ready t g (bare m t ++ planted m d) [s] := by
  obtain ⟨p,M,hp,_,pm,safe⟩ := first
  have bound (v : V m) : deg (bare m t) v ≤ 2 := by
    rw [bare,deg_flat_cycles]; split <;> decide
  have f : Free t 0 (bare m t) :=
    ⟨fun v => (bound _).trans (by decide),fun _ _ _ _ => bound _,fun _ _ _ _ => bound _⟩
  refine ⟨(0,p),rfl,hp,⟨rfl,?_,?_⟩⟩
  · simpa only [stage,List.flatMap_cons,List.flatMap_nil,List.append_nil] using f.add (by omega) p
  · have z : target t 0 = 1 := if_pos (by omega)
    refine (Preserves.of_safe safe).trans (.of_perm g ?_)
    simp only [stage,List.flatMap_cons,List.flatMap_nil,List.append_nil,added,z,List.append_assoc]
    exact pm.symm.append_left _

end CubicRing
