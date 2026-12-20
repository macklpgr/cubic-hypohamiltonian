import AssemblyDegree
import AssemblyShort

namespace Cubic.Assembly
open List Node

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

variable {V : Port → Type} (P : ∀ i : Port, Piece (V i))

theorem room (R : Edges Node) (L : ∀ i : Port, Edges (V i)) (i : Port) :
    R.length + (L i).length ≤ (join P R L).length := by
  rw [size]
  have a := allPorts i
  simp [ports] at a
  rcases a with rfl|rfl|rfl|rfl <;> omega

theorem room2 (R : Edges Node) (L : ∀ i : Port, Edges (V i)) (i j : Port) (ne : j ≠ i) :
    R.length + (L i).length + (L j).length ≤ (join P R L).length := by
  rw [size]
  have a := allPorts i
  have b := allPorts j
  simp [ports] at a b
  rcases a with rfl|rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl|rfl <;> first | exact (ne rfl).elim | omega

variable [∀ i, DecidableEq (V i)] {g : Nat}

theorem closed_iff (R : Edges Node) (L : ∀ i : Port, Edges (V i)) :
    Closed (join P R L) ↔ evenTree R ∧ ∀ i, (P i).Trace (L i) (boundary R i) := by
  constructor
  · intro h
    exact ⟨fun t => by rw [← degRoot P R L t]; exact h _,
           fun i x => by rw [← degInside P R L i x]; exact h _⟩
  · rintro ⟨ht,hi⟩ (t|⟨i,x⟩)
    · exact (degRoot P R L t).symm ▸ ht t
    · exact (degInside P R L i x).symm ▸ hi i x

theorem high (bd : ∀ i, (P i).Bound g) : High g (edges P) := by
  intro C sub even non
  obtain ⟨R,L,hR,hL,rfl⟩ := split_join P sub
  obtain ⟨ht,hp⟩ := (closed_iff P R L).mp even
  by_cases r : R = []
  · subst R
    have live : ∃ i, L i ≠ [] := by
      apply Classical.byContradiction
      intro none
      have e : ∀ i, L i = [] := fun i => Classical.byContradiction (fun h => none ⟨i,h⟩)
      exact non (by simp [join,e])
    obtain ⟨i,hi⟩ := live
    have cl : Closed (L i) := by
      intro x
      simpa [boundary] using hp i x
    exact ((bd i).high _ (hL i) cl hi).trans (by simpa using room P [] L i)
  · have bounds := fun i hn =>
      (bd i).openPath (L i) (hL i) (boundary R i) (boundary_nd hR i) hn (hp i)
    obtain ⟨length,i,hi,alt⟩ := shape hR ht r (fun i h => (bounds i h).1)
    have fits := room P R L i
    obtain ⟨_,five,two,same⟩ := bounds i hi
    rcases alt with long|s|s|⟨j,ne,hj⟩
    · omega
    · have := same (.inl s); omega
    · have := same (.inr s); omega
    · have other := (bounds j hj).2.2.1
      have both := room2 P R L i j ne
      omega

-- Only the distinguished D0 piece is used. The external return runs
-- along its two leaves in the first row and their common centre.
def back : Edges Node :=
  [(tree 0,pin 1 0),(tree 0,tree 2),(tree 2,tree 3),(tree 3,pin 1 2)]
theorem back_ok : back <+ wiring ∧ (∀ t, deg back (tree t) % 2 = 0) ∧
    (∀ i, i ≠ 1 → boundary back i = []) ∧ boundary back 1 = [0,2] := by decide +kernel

def only (F : Edges (V 1)) : ∀ i : Port, Edges (V i) :=
  fun i => if e : (1 : Port) = i then e ▸ F else []

theorem embed_exact {F : Edges (V 1)} (sf : F <+ (P 1).es)
    {R : Edges Node} (sr : R <+ wiring) (ev : evenTree R)
    (zero : ∀ i, i ≠ 1 → boundary R i = [])
    (tr : (P 1).Trace F (boundary R 1)) (len : F.length + R.length = g)
    (pos : 0 < g) :
    ∃ C : Edges (Vertex V), C <+ edges P ∧ Closed C ∧ C.length = g ∧ C ≠ [] := by
  have sub : ∀ i, only F i <+ (P i).es := by
    intro i
    by_cases h : i = 1
    · subst i; simpa [only]
    · simp [only,Ne.symm h]
  have exactLen : (join P R (only F)).length = g := by
    rw [size]
    simp [only]
    omega
  refine ⟨join P R (only F),join_sub P sr sub,(closed_iff P _ _).mpr ⟨ev,?_⟩,exactLen,?_⟩
  · intro i
    by_cases h : i = 1
    · subst i; simpa [only]
    · intro x
      simp [only,Ne.symm h,zero i h,deg]
  · intro he; rw [he] at exactLen; simp at exactLen; omega

theorem girth (bd : ∀ i, (P i).Bound g) (sharp : (P 1).Sharp g) :
    Exact g (edges P) := by
  refine ⟨high P bd,?_⟩
  rcases sharp with ⟨F,hf,cl,len,ne⟩|⟨F,hf,tr,len⟩
  · have pos : 0 < g := by rw [← len]; exact length_pos_iff.mpr ne
    exact embed_exact P hf (R := []) (nil_sublist _) (by intro t; simp [deg])
      (fun i _ => rfl) (by intro x; simpa [boundary] using cl x) len pos
  · obtain ⟨sr,ev,z,b⟩ := back_ok
    exact embed_exact P hf sr (fun t => Nat.even_iff.mpr (ev t)) z (by rw [b]; exact tr)
      len (by omega)

#print axioms girth
end Cubic.Assembly
