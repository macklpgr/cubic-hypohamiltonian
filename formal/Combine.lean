import Eight
import Actual

namespace Eight
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def removes : List Nat → List Nat → Bool
  | [], t => t.isEmpty
  | x::xs, t => t.contains x && removes xs (t.erase x)

theorem removes_sound {s t : List Nat} (h : removes s t = true) : s.Perm t := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [removes]
  | cons x xs ih =>
    simp [removes] at h
    exact (List.Perm.cons x (ih h.2)).trans (List.perm_cons_erase h.1).symm

theorem sameGraph (x : Nat) (hx : x < n) : (adj x).Perm (Bag.adj124 x) := by
  have checked : (List.range n).all (fun i => removes (adj i) (Bag.adj124 i)) = true :=
    by decide +kernel
  exact removes_sound (List.all_eq_true.mp checked x (List.mem_range.mpr hx))

/-- Graph facts in a list model. The edge and neighbour lists describe the
    same graph. Nonexistence is phrased in terms of a connected spanning
    degree-two edge selection. Existence after deletion is by cyclic vertex
    orders. Returns concerns nonbacktracking returns at most seven edges long. -/
theorem verified124 :
    n = 124 ∧ Bag.edges124.length = 186 ∧
    (∀ x, x < n → (adj x).Perm (Bag.adj124 x)) ∧
    (∀ x, x < n → vertexOK x) ∧
    (octagon.Nodup ∧ octagon.length = 8 ∧ octagon.all (· < n) = true ∧ closed octagon = true) ∧
    (∀ x, x < n → ∀ y ∈ adj x, ¬ Returns x x y 6) ∧
    (∀ x, x < n → ∃ cycle : List Nat, closed cycle = true ∧ cycle.Perm ((List.range n).erase x)) ∧
    (∀ pick : Bag.Pair → Bool,
       ((Bag.edges124.filter pick).flatMap Bag.ends).Perm (List.range n ++ List.range n) →
       (∀ f : Nat → Bool, ∀ u ∈ List.range n, ∀ v ∈ List.range n, f u ≠ f v →
           ∃ e ∈ Bag.edges124.filter pick, f e.1 ≠ f e.2) → False) :=
  ⟨rfl, by decide +kernel, sameGraph, simpleCubic, exactEight, noShorter,
    everyDeletion, Bag.nonHamiltonian124⟩

#print axioms sameGraph
#print axioms verified124
end Eight
