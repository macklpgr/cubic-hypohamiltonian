import Base

/- Add a pair x,y with edges x--v, y--u and x--y, replacing the
   opposite-color ports u,v. First use u=0,v=3, then u=0,v=2. -/
namespace Cubic.Rung
open List
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

inductive WithPair (A : Type) where
  | fresh (c : Bool)
  | old (x : A)
  deriving DecidableEq, Repr
open WithPair
abbrev Tip := WithPair Port
def x : Tip := fresh false
def y : Tip := fresh true

def a (s : Bool) : Port := if s then 3 else 2
def b (s : Bool) : Port := if s then 2 else 3
def term (s : Bool) (i : Port) : Tip :=
  if i = 0 then x else if i = 1 then old 1 else if i = 2 then y else old (b s)

def span (s : Bool) : Edges Tip := [(x,old (a s)),(y,old 0),(x,y)]
def pair : List Bool := [false,true]
def oldSide : Tip → Option Port | fresh _ => none | old i => some i
def freshSide : Tip → Option Bool | fresh c => some c | old _ => none
def o (ts : List Tip) : List Port := ts.filterMap oldSide
def z (ts : List Tip) : List Bool := ts.filterMap freshSide

def push {U W : Type} (f : U → W) (e : U × U) : W × W := (f e.1, f e.2)

variable {V : Type} (P : Piece V)

def plug : Tip → WithPair V | fresh c => fresh c | old i => old (P.port i)
def living (N : List Bool) (L : List V) : List (WithPair V) := N.map fresh ++ L.map old
def graft (R : Edges Tip) (F : Edges V) : Edges (WithPair V) :=
  R.map (push (plug P)) ++ F.map (push old)
def tone : WithPair V → Bool | fresh c => c | old v => P.col v

def extend (s : Bool) : Piece (WithPair V) :=
  ⟨living pair P.vs,graft P (span s) P.es,tone P,plug P ∘ term s⟩

theorem length (s : Bool) : (extend P s).vs.length = P.vs.length + 2 := by
  simp [extend,living,pair]

theorem sub {R : Edges Tip} {F : Edges V} {s : Bool}
    (sr : R <+ span s) (sf : F <+ P.es) :
    graft P R F <+ (extend P s).es := (sr.map _).append (sf.map _)

theorem size (R : Edges Tip) (F : Edges V) :
    (graft P R F).length = R.length + F.length := by simp [graft]

theorem incidence (R : Edges Tip) (F : Edges V) :
    (graft P R F).flatMap ends =
      ((R.flatMap ends).map (plug P)) ++ (F.flatMap ends).map old := by
  rw [graft,flatMap_append,flatMap_map,flatMap_map,map_flatMap,map_flatMap]
  rfl

theorem oldMem (i : V) (N : List Bool) (L : List V) :
    old i ∈ living N L ↔ i ∈ L := by simp [living]
theorem freshMem (c : Bool) (N : List Bool) (L : List V) :
    fresh c ∈ living N L ↔ c ∈ N := by simp [living]
theorem oldInj : Function.Injective (@old V) := by intro u v e; cases e; rfl
theorem freshInj : Function.Injective (@fresh V) := by intro u v e; cases e; rfl

variable [DecidableEq V]
theorem oldCount (v : V) (N : List Bool) (L : List V) :
    (living N L).count (old v) = L.count v := by
  have e : old v ∉ N.map fresh := by simp
  rw [living,count_append,count_eq_zero.mpr e,Nat.zero_add]
  induction L with
  | nil => rfl
  | cons h t ih => simp [count_cons,ih]
theorem freshCount (c : Bool) (N : List Bool) (L : List V) :
    (living N L).count (fresh c) = N.count c := by
  have e : fresh c ∉ L.map old := by simp
  rw [living,count_append,count_eq_zero.mpr e,Nat.add_zero]
  induction N with
  | nil => rfl
  | cons h t ih => simp [count_cons,ih]

theorem oCount (v : V) (K : List Tip) :
    (K.map (plug P)).count (old v) = ((o K).map P.port).count v := by
  induction K with
  | nil => rfl
  | cons i K ih =>
    cases i <;> simp [o,count_cons,plug,oldSide] at ih ⊢ <;> exact ih
theorem zCount (c : Bool) (K : List Tip) :
    (K.map (plug P)).count (fresh c) = (z K).count c := by
  induction K with
  | nil => rfl
  | cons i K ih =>
    cases i <;> simp [z,count_cons,plug,freshSide] at ih ⊢ <;> exact ih

theorem oDeg (R : Edges Tip) (F : Edges V) (v : V) :
    deg (graft P R F) (old v) =
      ((o (R.flatMap ends)).map P.port).count v + deg F v := by
  rw [deg,incidence,count_append,oCount]
  exact congrArg _ (oldCount v [] (F.flatMap ends))
theorem zDeg (R : Edges Tip) (F : Edges V) (c : Bool) :
    deg (graft P R F) (fresh c) = (z (R.flatMap ends)).count c := by
  rw [deg,incidence,count_append,zCount]
  have e : fresh c ∉ (F.flatMap ends).map old := by simp
  rw [count_eq_zero.mpr e,Nat.add_zero]

theorem oPins (s : Bool) (v : V) (K : List Port) :
    (K.map (extend P s).port).count (old v) =
      ((o (K.map (term s))).map P.port).count v := by
  rw [← oCount,map_map]
  rfl
theorem zPins (s : Bool) (c : Bool) (K : List Port) :
    (K.map (extend P s).port).count (fresh c) =
      (z (K.map (term s))).count c := by
  rw [← zCount P,map_map]
  rfl

theorem valid (h : P.Valid) (s : Bool) : (extend P s).Valid := by
  constructor
  · refine List.nodup_append.mpr ⟨Nodup.map freshInj (show pair.Nodup by decide),
      h.distinct.map oldInj,?_⟩
    intro i hi j hj
    obtain ⟨_,_,rfl⟩ := mem_map.mp hi
    obtain ⟨_,_,rfl⟩ := mem_map.mp hj
    simp
  · have inj : ∀ s i j, term s i = term s j → i = j := by decide
    have ip : Function.Injective (plug P) := by
      rintro (c|i) (d|j) e <;> simp [plug] at e ⊢
      · exact e
      · exact h.inj e
    exact fun i j eq => inj s i j (ip eq)
  · intro i
    change plug P (term s i) ∈ living pair P.vs
    cases term s i with
    | fresh c => cases c <;> simp [plug,freshMem,pair]
    | old j => exact (oldMem _ _ _).mpr (h.mem j)
  · have colour : ∀ s i, (match term s i with | fresh c => c | old j => side j) = side i := by
      decide
    intro i
    have eq := colour s i
    change tone P (plug P (term s i)) = side i
    cases e : term s i <;> simp [e,plug,tone,h.colour] at eq ⊢ <;> exact eq
  · simp [extend,living,pair,Function.comp_def,tone,h.balanced]
  · intro e he
    change e ∈ graft P (span s) P.es at he
    rcases mem_append.mp he with new|prev
    · obtain ⟨t,ht,rfl⟩ := mem_map.mp new
      simp [span] at ht
      rcases ht with rfl|rfl|rfl <;> cases s <;>
        simp [extend,push,plug,x,y,tone,h.colour,a,side]
    · obtain ⟨t,ht,rfl⟩ := mem_map.mp prev
      exact h.bip t ht
  · rintro (c|v)
    · rw [zPins]
      change deg (graft P (span s) P.es) (fresh c) + _ = 3 * (living pair P.vs).count (fresh c)
      rw [zDeg, freshCount]
      cases s <;> cases c <;> decide
    · rw [oPins]
      change deg (graft P (span s) P.es) (old v) + _ = 3 * (living pair P.vs).count (old v)
      rw [oDeg,oldCount,← h.cubic]
      have per : ∀ s, ((o ((span s).flatMap ends)) ++ (o (ports.map (term s)))).Perm ports := by
        intro st
        exact List.perm_iff_count.mpr (by cases st <;> decide)
      have eq := ((per s).map P.port).count_eq v
      rw [map_append,count_append] at eq
      omega
end Cubic.Rung
