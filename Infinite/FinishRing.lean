import BuildRing
import Plant
import RingSharp

namespace CubicRing
open Cubic
variable {m t g : ℕ}

private theorem mid_swap {α : Type} (a b c d : List α) :
    (a ++ b ++ (c ++ d)).Perm (a ++ c ++ (b ++ d)) := by
  simpa only [List.append_assoc] using
    ((List.perm_append_comm (l₁ := b) (l₂ := c)).append_right d).append_left a

private theorem block_perm (ls : History m) (a : ℕ) (h : a + ls.length = t)
    (order : ls.map Prod.fst = List.range' a ls.length) :
    (block ls 0).Perm ((ls.map Prod.fst).flatMap (cycle m) ++ ls.flatMap (added t)) := by
  induction ls generalizing a with
  | nil => simp [block]
  | cons s ss ih =>
    rw [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at order
    rw [List.length_cons] at h
    have next : (ss.map Prod.fst).headD 0 = target t s.1 := by
      rw [order.1,order.2,target]
      cases ss with
      | nil => simp at h; simp [← h]
      | cons x xs =>
        rw [List.length_cons] at h ⊢
        rw [List.range'_succ,List.headD_cons,if_pos (by omega)]
    rw [block,next,List.map_cons,List.flatMap_cons,List.flatMap_cons]
    have e := ih (a+1) (by omega) order.2
    refine (e.append_left (cycle m s.1 ++ added t s)).trans ?_
    exact mid_swap _ _ _ _

theorem stage_perm {ls : History m} (h : ls.length = t)
    (order : ls.map Prod.fst = List.range ls.length) : (stage t ls).Perm (ring ls) := by
  have hb := block_perm (t := t) ls 0 (by omega) (order.trans List.range_eq_range')
  have hd : (ls.map Prod.fst).headD 0 = 0 := by
    rw [order,List.range_eq_range']
    cases ls <;> simp [List.range'_succ]
  rw [ring,hd]
  rw [order,h] at hb
  exact hb.symm

/-- Construct the links and partition the part away from the roots into two
universal runs. The second run may be longer. The logarithmic length bound
from the paper reserves space for three. -/
theorem link_all {d : ℕ} [NeZero m] (hg : 4 ≤ g) (hm : 1024*2^g ≤ m)
    (ht : 3*(1+steps m)+3 ≤ t) (first : FirstLink m t d g) :
    ∃ (s u : Layer m) (ss xs ys : History m),
      s.1 = 0 ∧ u.1 = 1 ∧ s.2 0 = 0 ∧ (s::u::ss).length = t ∧
      ((s::u::ss).map Prod.fst).Nodup ∧ u::ss = xs ++ ys ∧
      Universal (CubicCuts.action m) xs ∧ Universal (CubicCuts.action m) ys ∧
      Preserves g (bare m t ++ planted m d) (ring (s::u::ss)) := by
  have sh : ShiftLaw (CubicCuts.action m) := fun _ => CubicCuts.shift
  have ex := grow (t := t) (B := bare m t ++ planted m d) hg hm
  obtain ⟨s,hs,hz,r⟩ := start_ready (by omega) first
  obtain ⟨x,hx,ux,rx⟩ := extend_strip hg hm sh ex r (by simp; omega)
  obtain ⟨y,hy,uy,ry⟩ := extend_strip hg hm sh ex rx (by simp; omega)
  obtain ⟨z,sz,rz⟩ := ex.more ry (t - (([s] ++ x) ++ y).length)
    (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
  let q := x ++ (y ++ z)
  have rq : Ready t g (bare m t ++ planted m d) (s :: q) := by
    simpa only [List.append_assoc,List.singleton_append] using rz
  have len : (s :: q).length = t := by
    dsimp only [q]
    simp only [List.length_append,List.length_cons,List.length_nil] at sz ⊢
    omega
  have pn := rq.history.trans (Preserves.of_perm g (stage_perm len rq.order))
  have nd : ((s::q).map Prod.fst).Nodup := by rw [rq.order]; exact List.nodup_range
  have eq : q = x ++ (y ++ z) := rfl
  generalize q = l at rq len pn nd eq
  cases l with
  | nil => simp at len; omega
  | cons u ss =>
    have ordr := rq.order
    rw [List.length_cons,List.length_cons,List.range_eq_range',List.range'_succ,List.range'_succ] at ordr
    have hu : u.1 = 1 := (List.cons.inj (List.cons.inj ordr).2).1
    exact ⟨s,u,ss,x,y++z,hs,hu,hz,len,nd,eq,ux,uy.append z,pn⟩

/-- A sharp piece can always be made with the requested width and layer
count. For odd girth the distinguished short cycle is broken at its roots. -/
theorem large_piece (m t g : ℕ) (hg : 6 ≤ g) (hw : 1024*2^g ≤ m)
    (ht : 3*(1+steps m)+3 ≤ t) :
    ∃ P : Piece (V m), P.Good g ∧ P.Sharp g ∧ P.vs.length = 2*m*t - 2 := by
  let d := (g-4)/2
  have he : g = 2*d+4 ∨ g = 2*d+5 := by unfold d; omega
  have hd : 1 ≤ d := by omega
  have wt : 2*d+8 ≤ m := by have h := Nat.lt_two_pow_self (n := g); omega
  haveI : NeZero m := ⟨by omega⟩
  have hp := plant hd (t := t) (by omega) wt
  have hf := firstLink hd (t := t) (by omega) wt (by omega) hw
  obtain ⟨s,u,ss,x,y,hs,hu,hz,len,nd,eq,X,Y,safe⟩ := link_all (by omega) hw ht hf
  have hi : High (g-1) (ring (s::u::ss)) :=
    safe.high (by omega) (fun E sub cl ne => le_trans (by omega) (hp.high E sub cl ne))
  have h5 : 5 ≤ m := by omega
  have good (i : Fin m) := goodRing (CubicCuts.spec h5) h5 nd eq X Y i hi
  rcases he with e|e
  · refine ⟨piece s u ss 2,good 2 ?_,by rw [e]; exact sharpEven hp hs safe.sub,?_⟩
    · have hw' : High g (ring (s::u::ss)) := safe.high le_rfl (by rw [e];exact hp.high)
      exact fun _ h => hw' _ (h.trans List.filter_sublist)
    · rw [pieceLength,len]
  · refine ⟨piece s u ss 0,good 0 ?_,by rw [e]; exact sharpOdd hp hs hu hz safe.sub,?_⟩
    · change High g (remove (R s.1 0) (L s.1 0) (ring _))
      rw [hs]
      exact (safe.restrict _).high le_rfl (by rw [e]; exact hp.broken)
    · rw [pieceLength,len]

#print axioms large_piece
end CubicRing
