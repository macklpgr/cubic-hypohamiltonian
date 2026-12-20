import AssemblyCore

namespace Cubic.Assembly
open List Node
set_option maxHeartbeats 2000000

structure Plan where
  mask : Nat
  pairings : List (Edges Port)
  walk : List Node

def Plan.request (p : Plan) (i : Port) : Edges Port := p.pairings[i.val]?.getD []
def Plan.chosen (p : Plan) : Edges Node :=
  ((wiring.zipIdx).filter (fun e => p.mask.testBit e.2)).map Prod.fst

def Plan.links (p : Plan) : Edges Node :=
  p.chosen ++ ports.flatMap (fun i => (p.request i).map (liftE (pin i)))

def chain (es : Edges Node) : List Node → Bool
  | [] | [_] => true
  | x :: y :: t => (es.contains (x,y) || es.contains (y,x)) && chain es (y::t)

def intactOptions : List (Edges Port) :=
  [[(0,2)],[(0,3)],[(1,2)],[(1,3)],[(0,1),(2,3)],[(0,2),(1,3)]]

def allowed (d : Nat) (i : Port) (ps : Edges Port) : Bool :=
  if d = left i then ps == [others false]
  else if d = right i then ps == [others true]
  else intactOptions.contains ps

def Plan.correct (p : Plan) (d : Nat) : Bool :=
  p.chosen.isSublist wiring &&
  chain p.links p.walk &&
  trees.all (fun x =>
    if d = treeLab x then deg p.chosen (tree x) == 0
    else deg p.chosen (tree x) == 2 && p.walk.contains (tree x)) &&
  ports.all (fun i =>
    allowed d i (p.request i) &&
    (ports.all fun j => (boundary p.chosen i).count j == (pins (p.request i)).count j) &&
    ((pins (p.request i)).all fun j => p.walk.contains (pin i j)))

theorem chainConst (es : Edges Node) (f : Node → Bool) (c : ConstOn es f)
    (w : List Node) (h : chain es w = true) : ∀ x ∈ w, ∀ y ∈ w, f x = f y := by
  induction w with
  | nil => simp
  | cons x t ih =>
    cases t with
    | nil => simp
    | cons y u =>
      simp only [chain,Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem] at h
      have e : f x = f y := h.1.elim (fun hx => c (x,y) hx) (fun hy => (c (y,x) hy).symm)
      have all : ∀ z ∈ x::y::u, f z = f y := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl|hz'
        · exact e
        · exact ih h.2 z hz' y (by simp)
      exact fun a ha b hb => (all a ha).trans (all b hb).symm

theorem intact {W : Type} [DecidableEq W] (Q : Piece W) (h : Q.Flexible)
    (ps : Edges Port) (ok : ps ∈ intactOptions) : Q.Cover Q.vs ps := by
  simp [intactOptions] at ok
  rcases ok with rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.path _ _ rfl rfl
  · exact h.path _ _ rfl rfl
  · exact h.path _ _ rfl rfl
  · exact h.path _ _ rfl rfl
  · exact h.same
  · exact h.cross

theorem correct_spec {p : Plan} {d : Nat} (h : p.correct d = true) :
    p.chosen <+ wiring ∧ chain p.links p.walk = true ∧
    (∀ x, deg p.chosen (tree x) = (if d = treeLab x then 0 else 2) ∧
       (d ≠ treeLab x → tree x ∈ p.walk)) ∧
    ∀ i, allowed d i (p.request i) = true ∧
       (boundary p.chosen i).Perm (pins (p.request i)) ∧
       ∀ j ∈ pins (p.request i), pin i j ∈ p.walk := by
  simp only [Plan.correct, Bool.and_eq_true, List.isSublist_iff_sublist, List.all_eq_true,
    List.contains_iff_mem, beq_iff_eq] at h
  refine ⟨h.1.1.1,h.1.1.2,?_,?_⟩
  · intro x
    have ok := h.1.2 x (allTrees x)
    split <;> rename_i e <;> simp [e] at ok ⊢ <;> exact ok
  · intro i
    have ok := h.2 i (allPorts i)
    exact ⟨ok.1.1,List.perm_iff_count.mpr (fun j => ok.1.2 j (allPorts j)),ok.2⟩

end Cubic.Assembly
