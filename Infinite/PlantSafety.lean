import PlantCycle

namespace CubicRing
open Cubic
namespace PlantProof
variable {m t d g : ℕ}

theorem allowOne {A : EL m} {x y : V m} {f : V m → ℕ}
    (high : High g A) (lip : CGCat.Lip f A) (gap : g + f x ≤ f y + 1) :
    High g (A ++ [(x,y)]) := by
  intro K sub hc hn
  obtain ⟨F,T,rfl,hf,ht⟩ := List.sublist_append_iff.mp sub
  rcases List.sublist_cons_iff.mp ht with h | ⟨U,rfl,h⟩
  · simp only [List.sublist_nil] at h
    subst T
    rw [List.append_nil] at hc hn ⊢
    exact high F hf hc hn
  · simp only [List.sublist_nil] at h
    subst U
    have cl : Closed ((x,y)::F) := by
      intro z
      rw [show deg ((x,y)::F) z = deg (F ++ [(x,y)]) z from
        degPerm (List.perm_append_comm (l₁:=[(x,y)]) (l₂:=F)) z]
      exact hc z
    have hl : CGCat.Lip f F := fun e h => lip _ (hf.subset h)
    have hh := (dist hl cl).1
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

theorem reindex {A B : EL m} (h : A.Perm B) (hg : High g B) :
    High g A := by
  intro F hs hc hn
  obtain ⟨G,pm,sub⟩ := hs.subperm.trans h.subperm
  have gc : Closed G := by intro z; rw [degPerm pm]; exact hc z
  rw [← pm.length_eq]
  exact hg G sub gc (fun eq => hn ((pm.symm.trans (by rw [eq])).eq_nil))

variable [NeZero m]

/-- A single added edge cannot close a circuit between disjoint layers. -/
theorem secondOnly (hm : 2*d+8 ≤ m) (hg : g ≤ 2*d+5) (t : ℕ) :
    High g (bare m t ++ [(L 0 1, R 1 (Fin.ofNat m d))]) := by
  let f (v : V m) := if v.1 = 0 then 0 else g
  have lip : CGCat.Lip f (bare m t) := by
    intro e he
    obtain ⟨r,i,j,rfl,_⟩ := shape he
    simp [f,L,R]
  refine allowOne ?_ lip (by simp [f,L,R])
  intro K hs hc hn
  exact Nat.le_trans (by omega) (bareHigh (m:=m) (by omega) t K hs hc hn)

/-- Fold the integer coordinate around the layer. On layer zero measure
from the origin. On layer one measure down from the requested length.
The second planted edge then has endpoints of heights two and three. -/
def folded (m a : ℕ) := min a (2*m-a)

def height (d : ℕ) (z : V m) :=
  if z.1=0 then folded m (pos z) else 2*d+4-folded m (pos z)

theorem height_ok (hm : 2*d+8 ≤ m) :
    CGCat.Lip (height d) (bare m t ++ [(L 0 1,R 1 (Fin.ofNat m d))]) := by
  intro e he
  rcases List.mem_append.mp he with ha|ha
  · obtain ⟨r,i,j,rfl,hn⟩ := shape ha
    unfold Neighbors at hn
    simp only [height,pos,L,R,ite_true,ite_false,Bool.false_eq_true,
      Nat.add_zero,folded]
    split_ifs <;> omega
  · rw [List.mem_singleton] at ha
    subst e
    have one : (1 : Fin m).val = 1 := by
      change 1 % m = 1
      exact Nat.mod_eq_of_lt (by omega)
    simp only [height,pos,L,R,ite_true,ite_false,Bool.false_eq_true,Nat.one_ne_zero,
      one,Fin.val_ofNat,Nat.mod_eq_of_lt (show d < m by omega),folded]
    omega

theorem high (hm : 2*d+8 ≤ m) (t : ℕ) :
    High (2*d+4) (bare m t ++ planted m d) := by
  have h : High (2*d+4)
      ((bare m t ++ [(L 0 1,R 1 (Fin.ofNat m d))]) ++ [(L 0 0,R 1 0)]) := by
    apply allowOne (secondOnly hm (by omega) t) (height_ok hm)
    simp [height,folded,pos,L,R]
    omega
  rw [List.append_assoc] at h
  exact reindex (List.Perm.append_left _ (List.Perm.swap _ _ [])) h

theorem broken (hm : 2*d+8 ≤ m) (t : ℕ) :
    High (2*d+5) (remove (R 0 0) (L 0 0) (bare m t ++ planted m d)) := by
  have sub : List.Sublist (remove (R 0 0) (L 0 0) (bare m t ++ planted m d))
      (bare m t ++ [(L 0 1,R 1 (Fin.ofNat m d))]) := by
    unfold remove planted
    rw [List.filter_append,List.filter_cons_of_neg (by simp)]
    exact List.filter_sublist.append List.filter_sublist
  intro K hs
  exact secondOnly hm (by omega) t K (hs.trans sub)
end PlantProof
end CubicRing
