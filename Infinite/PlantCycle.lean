import CatalogueBound
import LeadContracts
import RingSplit

/- Unwrap a layer immediately after a chosen edge. Every other edge
then changes its coordinate by one, including the modular wrap. -/
namespace CubicRing
open Cubic
namespace PlantProof
variable {m t : ℕ}

/-- Removing one occurrence of (x,y) from an even selection forces
the remainder to bridge the full difference of any Lipschitz potential. -/
theorem dist {x y : V m} {F : EL m} {f : V m → ℕ}
    (lip : CGCat.Lip f F) (hc : Closed ((x,y)::F)) :
    f y ≤ f x + F.length ∧ f x ≤ f y + F.length := by
  have hh (v : V m) :
      (CGCat.mark v x + CGCat.mark v y + CGCat.count F v) % 2 = 0 := by
    have h := Nat.even_iff.mp (hc v)
    rw [← CGCat.count_deg,CGCat.count] at h
    exact h
  constructor
  · apply CGCat.escape lip (f y) F x (List.Subset.refl _)
    intro v hv
    have h := hh v
    have ne : v ≠ y := by rintro rfl; omega
    rw [show CGCat.mark v y = 0 by simp [CGCat.mark,ne]] at h
    omega
  · apply CGCat.escape lip (f x) F y (List.Subset.refl _)
    intro v hv
    have h := hh v
    have ne : v ≠ x := by rintro rfl; omega
    rw [show CGCat.mark v x = 0 by simp [CGCat.mark,ne]] at h
    omega

def pos (z : V m) : ℕ := 2*z.2.2.val + if z.2.1 then 1 else 0

def Neighbors (m a b : ℕ) :=
  a + 1 = b ∨ b + 1 = a ∨ (a+1=2*m ∧ b=0)

theorem shape {e : E m} (h : e ∈ bare m t) :
    ∃ r, ∃ i j : Fin m, e = (R r i,L r j) ∧ Neighbors m (2*i.val+1) (2*j.val) := by
  obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp hr with h1|h1
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h1
    exact ⟨r,i,i,rfl,.inr (.inl rfl)⟩
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h1
    refine ⟨r,i,finRotate m i,rfl,?_⟩
    cases m with
    | zero => exact i.elim0
    | succ n =>
      rw [coe_finRotate]
      split
      · next h => rw [h,Fin.val_last]; exact .inr (.inr ⟨by omega,rfl⟩)
      · exact .inl (by omega)

theorem bare_nd (hm : 5 ≤ m) : (bare m t).Nodup := by
  have nd (r : ℕ) (b : Bool) : (CubicRing.side m r b).Nodup := by
    exact (List.nodup_finRange _).map
      (fun _ _ h => congrArg (fun z : E m => z.1.2.2) h)
  apply List.nodup_flatMap.mpr
  constructor
  · intro r _
    apply List.nodup_append.mpr
    refine ⟨nd _ _,nd _ _,?_⟩
    intro e he e' he'
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp he'
    intro eq
    have id : i = j := congrArg (fun z : E m => z.1.2.2) eq
    subst j
    exact rNe hm i (congrArg (fun z : E m => z.2.2.2) eq.symm)
  · apply List.nodup_range.pairwise_of_forall_ne
    intro r _ s _ hne
    apply List.disjoint_left.mpr
    intro e he he'
    have fst (r : ℕ) (he : e ∈ cycle m r) : e.1.1 = r := by
      rcases List.mem_append.mp he with hr|hr <;>
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr <;> rfl
    exact hne ((fst r he).symm.trans (fst s he'))

def seam (m a b : ℕ) := if a+1=2*m ∧ b=0 then 0 else max a b

def unwrap (m s a : ℕ) := if s ≤ a then a-s else a+2*m-s

theorem acrossSeam (a b : ℕ) (ha : a < 2*m) (hb : b < 2*m)
    (h : Neighbors m a b) :
    unwrap m (seam m a b) a + 1 = unwrap m (seam m a b) b + 2*m ∨
    unwrap m (seam m a b) b + 1 = unwrap m (seam m a b) a + 2*m := by
  unfold Neighbors at h
  unfold unwrap seam
  split_ifs <;> omega

theorem awaySeam (i j u v : Fin m)
    (a : Neighbors m (2*i.val+1) (2*j.val))
    (b : Neighbors m (2*u.val+1) (2*v.val)) (ne : u ≠ i ∨ v ≠ j) :
    let s := seam m (2*i.val+1) (2*j.val)
    unwrap m s (2*u.val+1) ≤ unwrap m s (2*v.val) + 1 ∧
    unwrap m s (2*v.val) ≤ unwrap m s (2*u.val+1) + 1 := by
  unfold Neighbors at a b
  dsimp only
  unfold unwrap seam
  split_ifs <;> omega

theorem bareHigh (hm : 5 ≤ m) (t : ℕ) : High (2*m) (bare m t) := by
  intro F hs hc hn
  cases F with
  | nil => contradiction
  | cons e F =>
    have hnot := (List.nodup_cons.mp ((bare_nd hm).sublist hs)).1
    obtain ⟨r,i,j,rfl,adj⟩ := shape (hs.subset List.mem_cons_self)
    let s := seam m (2*i.val+1) (2*j.val)
    let f (v : V m) := if v.1 = r then unwrap m s (pos v) else 0
    have lip : CGCat.Lip f F := by
      intro e he
      obtain ⟨r',u,v,rfl,other⟩ := shape (hs.subset (List.mem_cons_of_mem _ he))
      by_cases eq : r' = r
      · subst r'
        have ne : u ≠ i ∨ v ≠ j := by
          by_cases h : u = i
          · subst u
            exact .inr (fun e => hnot (e ▸ he))
          · exact .inl h
        simpa [f,pos,L,R,s] using awaySeam i j u v adj other ne
      · simp [f,L,R,eq]
    have e := dist lip hc
    simp [f,pos,L,R] at e
    have cut := acrossSeam _ _ (by omega) (by omega) adj
    unfold s at e
    simp only [List.length_cons]
    omega

end PlantProof
end CubicRing
