import SafeMatching
import SafeAvoid
import SafeExchange

/-! One augmentation lemma serves both existence and the swap count.
For existence we extend along a list of distinct left indices. For a swap
at a specified index, remove that index and extend back to the full list. -/

namespace CubicSafe
open Cubic Equiv Finset

variable {V : Type} [DecidableEq V] {m g : ℕ}
variable {E : Edges V} {L R : Fin m ↪ V} {p : Perm (Fin m)}
variable {s t : List (Fin m)} {a c : Fin m}

omit [DecidableEq V] in
private theorem pairs_perm (L R : Fin m ↪ V) (p : Perm (Fin m)) (h : s.Perm t) :
    (pairs L R p s).Perm (pairs L R p t) := h.map _

omit [DecidableEq V] in
private theorem pairs_fixed (L R : Fin m ↪ V) (p : Perm (Fin m)) (ha : a ∉ s) (hc : c ∉ s) :
    pairs L R (p * swap a c) s = pairs L R p s := by
  apply List.map_congr_left
  intro i hi
  have hia : i ≠ a := fun e => ha (e ▸ hi)
  have hic : i ≠ c := fun e => hc (e ▸ hi)
  simp [swap_apply_of_ne_of_ne hia hic]

/-- If c is already matched, replace that pair by two. Otherwise add
just one pair, with the free right endpoint p c. -/
theorem augment (hs : s.Nodup) (ha : a ∉ s) (h : Safe g E (pairs L R p s))
    (hsep : Apart g (E ++ pairs L R p s) (L a) (R (p a)) (L c) (R (p c))) :
    Safe g E (pairs L R (p * swap a c) (a :: s)) := by
  by_cases hc : c ∈ s
  · have hp := List.perm_cons_erase hc
    have hrem : Safe g E ((L c, R (p c)) :: pairs L R p (s.erase c)) :=
      h.perm (pairs_perm L R p hp)
    have hsub : (pairs L R p (s.erase c)).Sublist (pairs L R p s) :=
      List.erase_sublist.map _
    have hsep' : Apart g (E ++ pairs L R p (s.erase c)) (L a) (R (p a)) (L c) (R (p c)) :=
      fun K hK => hsep K (hK.trans ((List.Sublist.refl E).append hsub).subset)
    have ha' : a ∉ s.erase c := fun he => ha (List.mem_of_mem_erase he)
    refine Safe.perm ?_ (pairs_perm L R (p * swap a c) (hp.cons a).symm)
    change Safe g E ((L a, R ((p * swap a c) a)) ::
      (L c, R ((p * swap a c) c)) :: pairs L R (p * swap a c) (s.erase c))
    rw [pairs_fixed L R p ha' hs.not_mem_erase, Perm.mul_apply, swap_apply_left,
      Perm.mul_apply, swap_apply_right]
    exact safe_exchange hrem hsep'
  · change Safe g E ((L a, R ((p * swap a c) a)) :: pairs L R (p * swap a c) s)
    rw [pairs_fixed L R p ha hc, Perm.mul_apply, swap_apply_left]
    apply safe_add h
    intro K hK hk
    obtain ⟨f,hf,h₁,_,_,h₂⟩ := hsep K hK hk
    exact ⟨f,hf,h₁,h₁,h₂,h₂⟩

theorem extend_safe (hdeg : ∀ x, deg E x ≤ 3) (hl : ∀ i, deg E (L i) ≤ 2)
    (hr : ∀ i, deg E (R i) ≤ 2) (hd : ∀ i j, L i ≠ R j)
    (hs : s.Nodup) (ha : a ∉ s) (h : Safe g E (pairs L R p s)) :
    ∃ B : Finset (Fin m), B.card ≤ 2 * (3 * 2^g) ∧
      ∀ c ∉ B, Safe g E (pairs L R (p * swap a c) (a :: s)) := by
  have hsum := subcubic_pairs L R p hs hdeg hl hr hd
  obtain ⟨B,hB,hgood⟩ := avoid (g := g) _ L R p hd hsum (L a) (R (p a))
  exact ⟨B,hB,fun c hc => augment hs ha h (hgood c hc)⟩

theorem complete (L R : Fin m ↪ V) (hm : 2 * (3 * 2^g) < m)
    (hdeg : ∀ x, deg E x ≤ 3) (hl : ∀ i, deg E (L i) ≤ 2)
    (hr : ∀ i, deg E (R i) ≤ 2) (hd : ∀ i j, L i ≠ R j)
    (hs : s.Nodup) : ∃ p, Safe g E (pairs L R p s) := by
  induction s with
  | nil =>
    refine ⟨1, ?_⟩
    intro _ _ _ hb _ _
    exact List.sublist_nil.mp hb
  | cons a s ih =>
    obtain ⟨ha,hs⟩ := List.nodup_cons.mp hs
    obtain ⟨p,hp⟩ := ih hs
    obtain ⟨B,hB,hgood⟩ := extend_safe hdeg hl hr hd hs ha hp
    have hlt : B.card < (univ : Finset (Fin m)).card := by
      simpa using hB.trans_lt hm
    obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card hlt
    exact ⟨_,hgood c hc⟩

theorem swaps (hdeg : ∀ x, deg E x ≤ 3) (hl : ∀ i, deg E (L i) ≤ 2)
    (hr : ∀ i, deg E (R i) ≤ 2) (hd : ∀ i j, L i ≠ R j)
    (h : Safe g E (matching L R p)) (a : Fin m) :
    ∃ B : Finset (Fin m), B.card ≤ 2 * (3 * 2^g) ∧
      ∀ c ∉ B, Safe g E (matching L R (p * swap a c)) := by
  have hs := List.nodup_finRange m
  have hrem : Safe g E (pairs L R p ((List.finRange m).erase a)) :=
    h.restrict (List.erase_sublist.map _)
  obtain ⟨B,hB,hgood⟩ := extend_safe hdeg hl hr hd (hs.erase a) hs.not_mem_erase hrem
  refine ⟨B,hB,fun c hc => (hgood c hc).perm ?_⟩
  exact pairs_perm L R (p * swap a c) (List.perm_cons_erase (List.mem_finRange a)).symm

end CubicSafe
