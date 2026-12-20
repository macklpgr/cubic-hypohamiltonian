import Base

/- The external forest and the sixteen attachment edges. The four pieces
   are numbered B0, D0, B1, D1. The twenty labels are those of Seed20. -/
namespace Cubic.Assembly
open List

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

abbrev Tree := Fin 12

inductive Node where
  | tree (x : Tree)
  | pin (i p : Port)
  deriving DecidableEq, Repr
open Node

def trees : List Tree := [0,1,2,3,4,5,6,7,8,9,10,11]
theorem allTrees : ∀ x : Tree, x ∈ trees := by decide
theorem allPorts : ∀ i : Port, i ∈ ports := by decide

def wiring : Edges Node :=
  [(tree 0,pin 1 0), (tree 0,tree 2), (tree 0,pin 2 0),
   (pin 0 0,tree 3), (pin 0 1,tree 9),
   (tree 1,tree 2), (tree 1,tree 4), (tree 1,tree 5),
   (pin 1 1,tree 4), (tree 2,tree 3), (tree 3,pin 1 2),
   (pin 0 2,tree 4), (pin 0 3,tree 11), (pin 1 3,tree 5),
   (tree 5,pin 2 3), (pin 2 1,tree 8), (pin 2 2,tree 6),
   (tree 6,tree 10), (tree 6,pin 3 2),
   (tree 7,tree 8), (tree 7,tree 10), (tree 7,tree 11),
   (pin 3 1,tree 8), (pin 3 0,tree 9), (tree 9,tree 10), (tree 11,pin 3 3)]

def treeLab (x : Tree) : Nat := [0,2,4,5,7,9,12,13,15,16,17,18][x.val]?.getD 0
def left (i : Port) : Nat := [1,3,10,14][i.val]?.getD 0
def right (i : Port) : Nat := [6,8,11,19][i.val]?.getD 0
def lab (i : Port) (c : Bool) := if c then right i else left i
def label : Node → Nat
  | tree x => treeLab x
  | pin i p => lab i (side p)

def which (i : Port) : Node → Option Port
  | tree _ => none
  | pin j p => if j == i then some p else none

def boundary (R : Edges Node) (i : Port) := (R.flatMap ends).filterMap (which i)

theorem wiring_deg : ∀ x : Tree, deg wiring (tree x) = 3 := by decide +kernel
theorem wiring_nd : wiring.Nodup := by decide +kernel
theorem wiring_ports : ∀ i : Port, (boundary wiring i).Nodup ∧
    ∀ p : Port, (boundary wiring i).count p = ports.count p := by decide +kernel

theorem boundary_sub {R : Edges Node} (hr : R <+ wiring) (i : Port) :
    boundary R i <+ boundary wiring i := by
  apply List.Sublist.filterMap
  generalize wiring = W at *
  induction hr with
  | slnil => exact Sublist.refl _
  | cons e _ ih =>
    rw [List.flatMap_cons]
    exact ih.trans (List.sublist_append_right _ _)
  | cons₂ e _ ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (Sublist.refl _).append ih

theorem wiring_perm (i : Port) : (boundary wiring i).Perm ports :=
  List.perm_iff_count.mpr (wiring_ports i).2

theorem boundary_nd {R : Edges Node} (hr : R <+ wiring) (i : Port) :
    (boundary R i).Nodup := List.Nodup.sublist (boundary_sub hr i) (wiring_ports i).1

variable {V : Port → Type}
abbrev Vertex (V : Port → Type) := Tree ⊕ (Σ i : Port, V i)
def root (x : Tree) : Vertex V := Sum.inl x
def inside (i : Port) (x : V i) : Vertex V := Sum.inr ⟨i,x⟩
def glue (P : ∀ i : Port, Piece (V i)) : Node → Vertex V
  | tree x => root x
  | pin i p => inside i ((P i).port p)

def liftE {A B : Type} (f : A → B) (e : A × A) : B × B := (f e.1, f e.2)
def bundle (R : List Tree) (U : ∀ i : Port, List (V i)) : List (Vertex V) :=
  R.map root ++ ports.flatMap (fun i => (U i).map (inside i))
def join (P : ∀ i : Port, Piece (V i)) (R : Edges Node)
    (L : ∀ i : Port, Edges (V i)) : Edges (Vertex V) :=
  R.map (liftE (glue P)) ++ ports.flatMap (fun i => (L i).map (liftE (inside i)))
def nodes (P : ∀ i : Port, Piece (V i)) : List (Vertex V) :=
  bundle trees (fun i => (P i).vs)
def edges (P : ∀ i : Port, Piece (V i)) : Edges (Vertex V) :=
  join P wiring (fun i => (P i).es)

theorem join_sub (P : ∀ i : Port, Piece (V i)) {R : Edges Node}
    {L : ∀ i : Port, Edges (V i)} (hR : R <+ wiring) (hL : ∀ i, L i <+ (P i).es) :
    join P R L <+ edges P := by
  unfold edges join
  apply (hR.map _).append
  generalize ports = ps
  induction ps with
  | nil => exact Sublist.refl _
  | cons i t ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact ((hL i).map _).append ih

theorem split_many {A : Type} (f : ∀ i : Port, V i → A) (U : ∀ i, List (V i))
    (ps : List Port) (nd : ps.Nodup) (C : List A)
    (sub : C <+ ps.flatMap (fun i => (U i).map (f i))) :
    ∃ L : ∀ i, List (V i), (∀ i, L i <+ U i) ∧ C = ps.flatMap (fun i => (L i).map (f i)) := by
  induction ps generalizing C with
  | nil =>
    simp at sub
    exact ⟨fun _ => [],fun i => nil_sublist _,by simpa⟩
  | cons i ps ih =>
    rw [List.flatMap_cons] at sub
    obtain ⟨a,b,rfl,sa,sb⟩ := List.sublist_append_iff.mp sub
    obtain ⟨l,hl,rfl⟩ := List.sublist_map_iff.mp sa
    obtain ⟨M,hm,rfl⟩ := ih (List.nodup_cons.mp nd).2 b sb
    let L : ∀ j, List (V j) := fun j => if h : i = j then h ▸ l else M j
    refine ⟨L,?_,?_⟩
    · intro j
      by_cases h : i = j
      · subst j; simpa [L]
      · simpa [L,h] using hm j
    · have con : ∀ j ∈ ps, L j = M j := by
        intro j hj
        have h : i ≠ j := fun eq => (List.nodup_cons.mp nd).1 (eq.symm ▸ hj)
        simp [L,h]
      have cmp : ps.flatMap (fun j => (L j).map (f j)) =
          ps.flatMap (fun j => (M j).map (f j)) := by
        exact List.flatMap_congr fun j hj => by rw [con j hj]
      rw [List.flatMap_cons, cmp]
      simp [L]

theorem split_join (P : ∀ i : Port, Piece (V i)) {C : Edges (Vertex V)}
    (sub : C <+ edges P) :
    ∃ R : Edges Node, ∃ L : ∀ i : Port, Edges (V i),
      R <+ wiring ∧ (∀ i, L i <+ (P i).es) ∧ C = join P R L := by
  unfold edges join at sub
  obtain ⟨a,b,rfl,sa,sb⟩ := List.sublist_append_iff.mp sub
  obtain ⟨R,hr,rfl⟩ := List.sublist_map_iff.mp sa
  obtain ⟨L,hl,rfl⟩ := split_many (V := fun i => V i × V i) (fun i => liftE (inside i))
    (fun i => (P i).es) ports (by decide) b sb
  exact ⟨R,L,hr,hl,rfl⟩

end Cubic.Assembly

namespace Cubic.Assembly
scoped instance (priority := high) vertexBEq {V : Port → Type} [∀ i, DecidableEq (V i)] :
    BEq (Vertex V) := instBEqOfDecidableEq
scoped instance (priority := high) vertexLawful {V : Port → Type} [∀ i, DecidableEq (V i)] :
    LawfulBEq (Vertex V) := by
  constructor
  · exact fun {x y} h => of_decide_eq_true h
end Cubic.Assembly
