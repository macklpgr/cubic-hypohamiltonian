import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fin.Basic
import Mathlib.Logic.Embedding.Basic

/- Edge occurrences are undirected, stored with an arbitrary orientation. Degrees
count both ends. A nonempty even sublist of minimum size is a shortest cycle,
including lengths one and two for loops and parallel edges. -/
namespace Cubic
abbrev Edges (V : Type) := List (V × V)
abbrev Port := Fin 4

variable {V : Type} [DecidableEq V]

def ends (e : V × V) : List V := [e.1, e.2]
def deg (E : Edges V) (v : V) := (E.flatMap ends).count v
def ConstOn (E : Edges V) (f : V → Bool) := ∀ e ∈ E, f e.1 = f e.2
def Closed (E : Edges V) : Prop := ∀ v, Even (deg E v)
def High (g : ℕ) (E : Edges V) : Prop :=
  ∀ F : Edges V, F.Sublist E → Closed F → F ≠ [] → g ≤ F.length
def Exact (g : ℕ) (E : Edges V) : Prop :=
  High g E ∧ ∃ F : Edges V, F.Sublist E ∧ Closed F ∧ F.length = g ∧ F ≠ []
def Ham (vs : List V) (E : Edges V) : Prop :=
  ∃ F : Edges V, F.Sublist E ∧
    (∀ v, deg F v = 2 * vs.count v) ∧
    ∀ f : V → Bool, ConstOn F f → ∀ x ∈ vs, ∀ y ∈ vs, f x = f y

structure Witness (n g : ℕ) (vs : List V) (es : Edges V) : Prop where
  distinct : vs.Nodup
  order : vs.length = n
  cubic : ∀ v, deg es v = 3 * vs.count v
  girth : Exact g es
  nonham : ¬ Ham vs es
  deletions : ∀ v ∈ vs, Ham (vs.erase v) es

def ExistsGraph (n g : ℕ) : Prop :=
  ∃ (V : Type) (_ : DecidableEq V) (vs : List V) (es : Edges V), Witness n g vs es

structure Piece (V : Type) where
  vs : List V
  es : Edges V
  col : V → Bool
  port : Port → V

def ports : List Port := [0,1,2,3]
def side (i : Port) : Bool := decide (2 ≤ i.val)
def others (c : Bool) : Port × Port := if c then (0,1) else (2,3)
def pins (ps : Edges Port) : List Port := ps.flatMap ends

namespace Piece
variable (P : Piece V)

structure Valid : Prop where
  distinct : P.vs.Nodup
  inj : Function.Injective P.port
  mem : ∀ i, P.port i ∈ P.vs
  colour : ∀ i, P.col (P.port i) = side i
  balanced : (P.vs.map P.col).count false = (P.vs.map P.col).count true
  bip : ∀ e ∈ P.es, P.col e.1 ≠ P.col e.2
  cubic : ∀ v, deg P.es v + (ports.map P.port).count v = 3 * P.vs.count v

def Cover (alive : List V) (ps : Edges Port) : Prop :=
  ∃ F : Edges V, F.Sublist P.es ∧
    (∀ v, deg F v + ((pins ps).map P.port).count v = 2 * alive.count v) ∧
    ∀ f : V → Bool, ConstOn F f →
      (∀ e ∈ ps, f (P.port e.1) = f (P.port e.2)) ∧
      ∀ v ∈ alive, ∃ i ∈ pins ps, f v = f (P.port i)

structure Flexible : Prop where
  path : ∀ a b : Port, side a = false → side b = true → P.Cover P.vs [(a,b)]
  same : P.Cover P.vs [(0,1),(2,3)]
  cross : P.Cover P.vs [(0,2),(1,3)]
  deletion : ∀ v ∈ P.vs, P.Cover (P.vs.erase v) [others (P.col v)]

def Trace (F : Edges V) (b : List Port) : Prop :=
  ∀ v, Even (deg F v + (b.map P.port).count v)

structure Bound (g : ℕ) : Prop where
  high : High g P.es
  openPath : ∀ F : Edges V, F.Sublist P.es → ∀ b : List Port, b.Nodup → b ≠ [] →
    P.Trace F b →
    2 ≤ b.length ∧ g ≤ F.length + 5 ∧ g ≤ 2 * F.length + 4 ∧
    ((b.Perm [0,2] ∨ b.Perm [1,3]) → g ≤ F.length + 4)

def Sharp (g : ℕ) : Prop :=
  (∃ F : Edges V, F.Sublist P.es ∧ Closed F ∧ F.length = g ∧ F ≠ []) ∨
   ∃ F : Edges V, F.Sublist P.es ∧ P.Trace F [0,2] ∧ F.length + 4 = g

structure Good (g : ℕ) : Prop extends P.Valid, P.Flexible, P.Bound g
end Piece
end Cubic
