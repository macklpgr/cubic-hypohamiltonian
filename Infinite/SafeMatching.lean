import SafeCore
import Mathlib.Data.List.FinRange

/-! Endpoint counts and transport for a matching restricted to a list of indices. -/
namespace CubicSafe
open Cubic Equiv

variable {V : Type} [DecidableEq V] {m g : ℕ}
variable {E M N : Edges V}

theorem Safe.perm (h : Safe g E M) (hp : M.Perm N) : Safe g E N := by
  intro A B ha hb he hn
  obtain ⟨C, hc, hsub⟩ := List.exists_perm_sublist hb hp.symm
  have p := hc.append_left A
  have hcl : Closed (A ++ C) := by
    intro v
    unfold deg
    rw [(p.flatMap_right ends).count_eq v]
    exact he v
  have hnil := h A C ha hsub hcl (p.length_eq.trans_lt hn)
  rw [hnil] at hc
  exact hc.nil_eq.symm

theorem Safe.restrict (h : Safe g E M) (hn : N.Sublist M) : Safe g E N :=
  fun A B ha hb => h A B ha (hb.trans hn)

theorem Safe.sublist (h : Safe g E M) {C : Edges V} (hc : C.Sublist (E ++ M))
    (he : Closed C) (hn : C.length < g) : C.Sublist E := by
  obtain ⟨A, B, rfl, ha, hb⟩ := List.sublist_append_iff.mp hc
  rw [h A B ha hb he hn, List.append_nil]
  exact ha

/-- Keep only the pairs indexed by s. The unused values of p reserve the
unused right endpoints, allowing augmentation by one transposition. -/
def pairs (L R : Fin m ↪ V) (p : Perm (Fin m)) (s : List (Fin m)) : Edges V :=
  s.map fun i => (L i, R (p i))

def matching (L R : Fin m ↪ V) (p : Perm (Fin m)) : Edges V :=
  (List.finRange m).map fun i => (L i, R (p i))

theorem deg_pairs {ι : Type} (s : List ι) (L R : ι → V) (v : V) :
    deg (s.map (fun i => (L i, R i))) v = (s.map L).count v + (s.map R).count v := by
  induction s with
  | nil => simp [deg]
  | cons i s ih =>
    unfold deg at *
    simp only [List.map_cons, List.flatMap_cons, List.count_append, ih, ends,
      List.count_cons, List.count_nil]
    omega

theorem deg_matching (L R : Fin m ↪ V) (p : Perm (Fin m)) (v : V) :
    deg (matching L R p) v =
      ((List.finRange m).map L).count v + ((List.finRange m).map R).count v := by
  have h := (p.map_finRange_perm.map R).count_eq v
  rw [List.map_map] at h
  exact (deg_pairs (List.finRange m) L (R ∘ p) v).trans (congrArg (_ + ·) h)

theorem subcubic_pairs (L R : Fin m ↪ V) (p : Perm (Fin m)) {s : List (Fin m)}
    (hs : s.Nodup) (hdeg : ∀ x, deg E x ≤ 3) (hl : ∀ i, deg E (L i) ≤ 2)
    (hr : ∀ i, deg E (R i) ≤ 2) (hd : ∀ i j, L i ≠ R j) :
    ∀ x, deg (E ++ pairs L R p s) x ≤ 3 := by
  intro x
  have he : deg (E ++ pairs L R p s) x =
      deg E x + ((s.map L).count x + (s.map (R ∘ p)).count x) := by
    rw [← deg_pairs]
    simp only [deg, List.flatMap_append, List.count_append, pairs, Function.comp_def]
  rw [he]
  have hL := List.nodup_iff_count_le_one.mp (hs.map L.injective) x
  have hR := List.nodup_iff_count_le_one.mp (hs.map (R.injective.comp p.injective)) x
  by_cases hx : x ∈ s.map L
  · have hn : x ∉ s.map (R ∘ p) := by
      obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
      intro k
      obtain ⟨j, _, hj⟩ := List.mem_map.mp k
      exact hd i (p j) (hi.trans hj.symm)
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
    have hv : deg E x ≤ 2 := hi ▸ hl i
    rw [List.count_eq_zero.mpr hn]
    omega
  rw [List.count_eq_zero.mpr hx]
  by_cases hy : x ∈ s.map (R ∘ p)
  · obtain ⟨j, _, hj⟩ := List.mem_map.mp hy
    have hv : deg E x ≤ 2 := by rw [← hj]; exact hr (p j)
    omega
  rw [List.count_eq_zero.mpr hy]
  simpa using hdeg x

end CubicSafe
