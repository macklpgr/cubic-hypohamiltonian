import RingRuns
namespace CubicRing
open Cubic Equiv
variable {m k : ℕ} {F : Action m} {xs ys : List (Layer m)} {X Y Z : Slots m k}

theorem subApp {α : Type} {a b c d : List α} (x : a.Subperm b) (y : c.Subperm d) :
    (a ++ c).Subperm (b ++ d) := by
  obtain ⟨a',p,h⟩ := x
  obtain ⟨c',q,g⟩ := y
  exact ⟨_,p.append q,h.append g⟩

@[simp] theorem degApp {α : Type} [DecidableEq α] (a b : Edges α) (v : α) :
    deg (a ++ b) v = deg a v + deg b v := by simp [deg]

@[simp] theorem constApp {α : Type} (a b : Edges α) (f : α → Bool) :
    ConstOn (a ++ b) f ↔ ConstOn a f ∧ ConstOn b f := by simp only [ConstOn,List.forall_mem_append]

theorem degPerm {α : Type} [DecidableEq α] {a b : Edges α} (h : a.Perm b) (v : α) :
    deg a v = deg b v := by
  exact List.Perm.count_eq (h.flatMap (f := ends) (g := ends) (fun _ _ => .refl _)) v

theorem constPerm {α : Type} {a b : Edges α} {f : α → Bool}
    (h : a.Perm b) (p : ConstOn a f) : ConstOn b f :=
  fun e he => p e (h.mem_iff.mpr he)

def seg (s : Layer m) (ss : List (Layer m)) (t : ℕ) :=
  link s ((ss.map Prod.fst).headD t) ++ block ss t

theorem block_cons (s : Layer m) (ss : List (Layer m)) (t : ℕ) :
    block (s::ss) t = cycle m s.1 ++ seg s ss t := by
  simp [block,seg]

theorem seg_nil (s : Layer m) (t : ℕ) : seg s [] t = link s t := by
  simp [seg,block]

theorem seg_cons (s q : Layer m) (ss : List (Layer m)) (t : ℕ) :
    seg s (q::ss) t = link s q.1 ++ (cycle m q.1 ++ seg q ss t) := by
  simp [seg,block]

theorem block_append (s : Layer m) (xs ys : List (Layer m)) (t : ℕ) :
    block (xs ++ s::ys) t = block xs s.1 ++ block (s::ys) t := by
  induction xs with
  | nil => simp [block]
  | cons q xs ih =>
    simp only [List.cons_append,block,ih,List.append_assoc]
    cases xs <;> simp

theorem seg_append (s q : Layer m) (xs ys : List (Layer m)) (t : ℕ) :
    seg s (xs ++ q::ys) t = seg s xs q.1 ++ (cycle m q.1 ++ seg q ys t) := by
  unfold seg
  rw [block_append,block_cons,List.append_assoc]
  congr 2
  cases xs <;> simp

@[simp] theorem vertices_cons (s : Layer m) (xs : List (Layer m)) :
    vertices (s::xs) = layerVs m s.1 ++ vertices xs := by simp [vertices]
@[simp] theorem vertices_app (xs ys : List (Layer m)) :
    vertices (xs ++ ys) = vertices xs ++ vertices ys := by simp [vertices]

structure Strip (s : Layer m) (ss : List (Layer m)) (t : ℕ)
    (X Y : Slots m k) (e : List (E m)) : Prop where
  sub : e.Subperm (seg s ss t)
  degs : ∀ v, deg e v = 2 * (vertices ss).count v +
      (labels fun j => L s.1 (X j)).count v + (labels fun j => R t (Y j)).count v
  cut : ∀ f, ConstOn e f →
      (∀ j, f (L s.1 (X j)) = f (R t (Y j))) ∧
      ∀ v ∈ vertices ss, ∃ j, f v = f (L s.1 (X j))

theorem deg_pairs (A B : Fin k → V m) (v : V m) :
    deg (labels fun j => (A j,B j)) v = (labels A).count v + (labels B).count v := by
  unfold labels
  generalize List.finRange k = l
  induction l with
  | nil => simp [deg]
  | cons a l ih =>
    simp only [List.map_cons,deg,List.flatMap_cons,ends,List.cons_append,List.nil_append,
      List.count_cons, beq_iff_eq] at *
    omega

theorem strip_nil (s : Layer m) (t : ℕ) (X : Slots m k) :
    ∃ e, Strip s [] t X (across s.2 X) e := by
  let A := fun j => L s.1 (X j)
  let B := fun j => R t (s.2 (X j))
  refine ⟨labels fun j => (A j,B j),?_,?_,?_⟩
  · rw [seg_nil]
    apply List.subperm_of_subset
    · apply List.nodup_finRange k |>.map
      intro x y h
      exact X.injective (congrArg (fun e : E m => e.1.2.2) h)
    · intro a ha
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
      exact List.mem_map.mpr ⟨X j,List.mem_finRange _,rfl⟩
  · intro v
    rw [deg_pairs]
    simp [vertices]
    rfl
  · intro f hf
    exact ⟨fun j => hf (A j,B j) (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩),
      by simp [vertices]⟩

theorem strip_run (hf : CutSpec F) (hk : 1 ≤ k) (s : Layer m) (t : ℕ)
    (h : run F xs (across s.2 X) Y) : ∃ e, Strip s xs t X Y e := by
  induction xs generalizing X s with
  | nil =>
    rw [run] at h
    subst Y
    exact strip_nil s t X
  | cons r xs ih =>
    rw [run] at h
    obtain ⟨b,h⟩ := h
    obtain ⟨a,ha⟩ := strip_nil s r.1 X
    obtain ⟨d,hd⟩ := ih r h
    let Z := across s.2 X
    let c := chosen r.1 b Z
    refine ⟨a ++ (c ++ d),?_,?_,?_⟩
    · rw [seg_cons,←seg_nil]
      exact subApp ha.sub (subApp List.filter_sublist.subperm hd.sub)
    · intro v
      have dc : deg c v + (labels fun i => R r.1 (Z i)).count v +
          (labels fun i => L r.1 (F k b Z i)).count v = 2 * (layerVs m r.1).count v :=
        hf.degree hk _ _ _ _
      rw [degApp,degApp,ha.degs,hd.degs,vertices_cons,List.count_append]
      simp only [vertices,List.flatMap_nil,List.count_nil,Z] at *
      omega
    · intro f hc
      rw [constApp,constApp] at hc
      obtain ⟨pa,_⟩ := ha.cut f hc.1
      obtain ⟨pc,vc⟩ := hf.cut hk r.1 Z b f hc.2.1
      obtain ⟨pd,vd⟩ := hd.cut f hc.2.2
      refine ⟨fun j => (pa j).trans ((pc j).trans (pd j)),?_⟩
      intro v hv
      rw [vertices_cons,List.mem_append] at hv
      rcases hv with hv|hv
      · obtain ⟨j,hj⟩ := vc _ hv
        exact ⟨j,hj.trans (pa j).symm⟩
      · obtain ⟨j,hj⟩ := vd _ hv
        exact ⟨j,hj.trans ((pc j).symm.trans (pa j).symm)⟩

theorem Universal.strip (h : Universal F xs) (hf : CutSpec F)
    (hk : 1 ≤ k) (h3 : k ≤ 3) (s : Layer m) (t : ℕ)
    (X Y : Slots m k) : ∃ e, Strip s xs t X Y e :=
  strip_run hf hk s t (h k hk h3 _ _)

theorem plain_strip (hf : CutSpec F) (hk : 1 ≤ k)
    (s : Layer m) (xs : List (Layer m)) (t : ℕ) (X : Slots m k) :
    ∃ Y e, Strip s xs t X Y e ∧
      Set.range Y = Set.range (fun j => (s.2.trans (transport xs)) (X j)) := by
  obtain ⟨Y,h,e⟩ := plain hf xs (across s.2 X)
  obtain ⟨a,ha⟩ := strip_run hf hk s t h
  exact ⟨Y,a,ha,e⟩

end CubicRing
