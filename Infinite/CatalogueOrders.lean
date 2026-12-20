import Catalogue26
import Catalogue28
import Catalogue30
import Catalogue32
import Catalogue34

open Cubic
namespace CGCat

/- Vertex types can change after insertion. Packages existentially carry
the local equality decision procedure along with the two certificates. -/
structure Bag where
  V : Type
  eq : DecidableEq V
  P : Piece V
  good : @Piece.Good V eq P 8
  sharp : @Piece.Sharp V eq P 8

def Ordinary (n : ℕ) : Prop := ∃ D : Bag, D.P.vs.length = n
def Large (n : ℕ) : Prop := ∃ D : Bag, D.P.vs.length = n ∧ @Wide D.V D.eq D.P

theorem small (r : ℕ) (h : r ≤ 3) : Ordinary (28 + 2*r) := by
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr with rfl|rfl|rfl|rfl
  · exact ⟨⟨_,inferInstance,C28.S,C28.good,C28.sharp⟩,C28.size⟩
  · exact ⟨⟨_,inferInstance,C30.S,C30.good,C30.sharp⟩,C30.size⟩
  · exact ⟨⟨_,inferInstance,C32.S,C32.good,C32.sharp⟩,C32.size⟩
  · exact ⟨⟨_,inferInstance,C34.S,C34.good,C34.sharp⟩,C34.size⟩

theorem expand {n : ℕ} (h : Large n) : Large (26+n) := by
  obtain ⟨⟨V,eq,P,hg,_⟩,hsize,hw⟩ := h
  dsimp only at hsize hw
  letI : DecidableEq V := eq
  obtain ⟨h1,h2,h3⟩ := grow C26.shell C26.plans hg hw
  exact ⟨⟨_,inferInstance,plug C26.S C26.q P,h1,h3⟩,
    (lengths C26.S C26.q P).trans (congrArg₂ Nat.add C26.size hsize),h2⟩

theorem expandable (k d : ℕ) (h : d = 0 ∨ d = 3) :
    Large (28 + 2*d + 26*k) := by
  induction k with
  | zero =>
    rcases h with rfl|rfl
    · exact ⟨⟨_,inferInstance,C28.S,C28.good,C28.sharp⟩,C28.size,C28.wide⟩
    · exact ⟨⟨_,inferInstance,C34.S,C34.good,C34.sharp⟩,C34.size,C34.wide⟩
  | succ k ih =>
    rw [show 28 + 2*d + 26*(k+1) = 26 + (28 + 2*d + 26*k) by omega]
    exact expand ih

/-- Thirteen consecutive even orders cover every residue modulo 26.
Only the first bag is expanded. Its base size is 28 or 34. -/
theorem four (n : ℕ) (he : Even n) (h : 124 ≤ n) :
    ∃ a b c d : Bag,
      12 + a.P.vs.length + b.P.vs.length + c.P.vs.length + d.P.vs.length = n := by
  have hn := Nat.even_iff.mp he
  let k := (n-124) / 26
  let r := ((n-124) % 26) / 2
  let x := if r ≤ 9 then 0 else 3
  let y := min (r-x) 3
  let z := min (r-x-y) 3
  let t := r-x-y-z
  have hr : n = 124 + 26*k + 2*r ∧ r ≤ 12 := by unfold k r; omega
  have hx : x = 0 ∨ x = 3 := by unfold x; split <;> simp
  have hy : y ≤ 3 := Nat.min_le_right _ _
  have hz : z ≤ 3 := Nat.min_le_right _ _
  have split : t ≤ 3 ∧ x+y+z+t = r := by
    unfold t z y x
    split <;> omega
  obtain ⟨a,ha,_⟩ := expandable k x hx
  obtain ⟨b,hb⟩ := small y hy
  obtain ⟨c,hc⟩ := small z hz
  obtain ⟨d,hd⟩ := small t split.1
  refine ⟨a,b,c,d,?_⟩
  rw [ha,hb,hc,hd]
  omega

def atPort (a b c d : Bag) (i : Port) : Bag :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

/-- Application to any proof of the common four-piece assembly theorem. -/
theorem instantiate
    (assemble : ∀ {V : Port → Type} [∀ i, DecidableEq (V i)]
      (P : ∀ i : Port, Piece (V i)),
      (∀ i, (P i).Good 8) → (P 1).Sharp 8 →
      ExistsGraph (12 + (P 0).vs.length + (P 1).vs.length +
        (P 2).vs.length + (P 3).vs.length) 8)
    (n : ℕ) (he : Even n) (h : 124 ≤ n) : ExistsGraph n 8 := by
  obtain ⟨a,b,c,d,rfl⟩ := four n he h
  let atP := atPort a b c d
  exact @assemble (fun i => (atP i).V) (fun i => (atP i).eq)
    (fun i => (atP i).P) (fun i => (atP i).good) (atP 1).sharp

#print axioms four
#print axioms instantiate
end CGCat
