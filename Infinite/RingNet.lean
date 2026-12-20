import RingStrip
namespace CubicRing
open Cubic Equiv
variable {m k : ℕ} {F : Action m}
abbrev EL (m : ℕ) := List (E m)
abbrev VL (m : ℕ) := List (V m)
def Same (f : V m → Bool) (p : EL m) : Prop :=
  ∀ e ∈ p, f e.1 = f e.2
def Reaches (f : V m → Bool) (p : EL m) (v : V m) : Prop :=
  ∃ e ∈ p, f v = f e.1

/-- A local certificate for disjoint paths. The list p records
    endpoint pairs. The support consists of vs together with credit
    (external endpoints included by a strip), with the vertices in
    holes removed. Counts let adjacent certificates cancel shared
    endpoints by addition. The cut condition checks both the pairing
    and the absence of components missing all endpoints. -/
structure Net (all : EL m) (vs credit holes : VL m) (p : EL m) (e : EL m) : Prop where
  sub : e.Subperm all
  dd : ∀ v, deg e v + deg p v + 2 * holes.count v =
    2 * vs.count v + 2 * credit.count v
  cc : ∀ f, ConstOn e f → Same f p ∧ ∀ v ∈ vs, v ∉ holes → Reaches f p v

def routePairs (A B : Fin k → V m) : EL m := labels fun i => (A i,B i)

theorem fromCut (hf : CutSpec F) (hk : 1 ≤ k) (t : ℕ) (b : Bool) (X : Slots m k) :
    Net (cycle m t) (layerVs m t) [] []
      (routePairs (fun j => R t (X j)) (fun j => L t (F k b X j))) (chosen t b X) := by
  refine ⟨List.filter_sublist.subperm,?_,?_⟩
  · intro v
    simp only [routePairs,deg_pairs,List.count_nil]
    have := hf.degree hk t X b v
    omega
  · intro f he
    obtain ⟨h,g⟩ := hf.cut hk t X b f he
    constructor
    · intro e e₁
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp e₁
      exact h i
    · intro v hv _
      obtain ⟨i,hi⟩ := g v hv
      exact ⟨_,List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩,hi⟩

variable {s : Layer m} {xs : List (Layer m)} {t : ℕ}
variable {X Y : Slots m k} {A e p : EL m} {vs c d : VL m}

theorem Strip.net (h : Strip s xs t X Y e) :
    Net (seg s xs t) (vertices xs)
     (labels (fun i => L s.1 (X i)) ++ labels (fun i => R t (Y i))) []
     (routePairs (fun i => L s.1 (X i)) (fun i => R t (Y i))) e := by
  refine ⟨h.sub,?_,?_⟩
  · intro v
    simp only [routePairs,deg_pairs,List.count_nil,List.count_append,h.degs]
    omega
  · intro f he
    obtain ⟨h,g⟩ := h.cut f he
    constructor
    · intro e e₁
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp e₁
      exact h i
    · intro v hv _
      obtain ⟨i,hi⟩ := g v hv
      exact ⟨_,List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩,hi⟩

@[simp] theorem degNil (v : V m) : deg [] v = 0 := by simp [deg]
@[simp] theorem degCons (x y v : V m) (a : EL m) :
    deg ((x,y)::a) v = deg a v + (if x=v then 1 else 0) + (if y=v then 1 else 0) := by
  simp [deg,ends,List.count_cons]
  omega

theorem countEq {α : Type} (b₁ b₂ : BEq α) [@LawfulBEq α b₁] [@LawfulBEq α b₂]
    (v : α) (l : List α) : @List.count α b₁ v l = @List.count α b₂ v l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : @BEq.beq α b₁ a v = @BEq.beq α b₂ a v := by
      apply Bool.eq_iff_iff.mpr
      exact (@beq_iff_eq α b₁ _ a v).trans (@beq_iff_eq α b₂ _ a v).symm
    rw [@List.count_cons α b₁,@List.count_cons α b₂,e,ih]

theorem noIncident (h : deg e (v : V m) = 0) (a : E m) (ha : a ∈ e) :
    a.1 ≠ v ∧ a.2 ≠ v := by
  have hz : v ∉ e.flatMap ends := by
    apply List.count_eq_zero.mp
    exact (countEq _ _ _ _).trans h
  simp only [List.mem_flatMap,ends,List.mem_cons,List.not_mem_nil,or_false] at hz
  constructor
  · exact fun h => hz ⟨a,ha,Or.inl h.symm⟩
  · exact fun h => hz ⟨a,ha,Or.inr h.symm⟩

def repl (u w : V m) (v : V m) := if v=u then w else v
def rep (u w : V m) (p : EL m) :=
  p.map fun a => (repl u w a.1,repl u w a.2)

theorem repDeg (u w v : V m) (p : EL m) :
    deg (rep u w p) v + (if u=v then deg p u else 0) =
    deg p v + (if w=v then deg p u else 0) := by
  induction p with
  | nil => simp [rep]
  | cons a p ih =>
    rcases a with ⟨x,y⟩
    simp only [rep,List.map_cons,degCons] at *
    by_cases hx : x=u <;> by_cases hy : y=u <;>
      simp only [repl,hx,hy,ite_false,ite_true] at * <;> split_ifs at * <;> grind

theorem Net.peel (h : Net A vs c d p e) (u w : V m) (ne : u ≠ w)
    (hc : deg e u = 1) (hp : deg p u = 1)
    (he : (u,w) ∈ e ∨ (w,u) ∈ e) :
    ∃ e', Net A vs c (u::d) (rep u w p) e' ∧ e'.Sublist e := by
  obtain ⟨e',hs,perm⟩ : ∃ e', e'.Sublist e ∧
      (e.Perm ((u,w)::e') ∨ e.Perm ((w,u)::e')) := by
    rcases he with he|he
    · exact ⟨_,List.erase_sublist,.inl (List.perm_cons_erase he)⟩
    · exact ⟨_,List.erase_sublist,.inr (List.perm_cons_erase he)⟩
  have cut : ∀ v, deg e v = deg e' v + (if u=v then 1 else 0) + (if w=v then 1 else 0) := by
    intro v
    rcases perm with z|z <;> rw [degPerm z,degCons]
    omega
  have hz : deg e' u = 0 := by have := cut u; simp [hc,ne.symm] at this; omega
  refine ⟨e',⟨hs.subperm.trans h.sub,?_,?_⟩,hs⟩
  · intro v
    have h₁ := h.dd v
    have h₂ := cut v
    have h₃ := repDeg u w v p
    rw [hp] at h₃
    simp only [List.count_cons,beq_iff_eq]
    omega
  · intro f hf
    have hg : ConstOn e (f ∘ repl u w) := by
      have hh : ConstOn e' (f ∘ repl u w) := by
        intro a ha
        obtain ⟨n₁,n₂⟩ := noIncident hz a ha
        simpa [repl,n₁,n₂] using hf a ha
      rcases perm with z|z <;> apply constPerm z.symm <;>
        intro a ha <;> rcases List.mem_cons.mp ha with rfl|ha
      · simp [repl]
      · exact hh a ha
      · simp [repl]
      · exact hh a ha
    obtain ⟨hc',hr⟩ := h.cc _ hg
    constructor
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact hc' b hb
    · intro v hv hd
      rw [List.mem_cons,not_or] at hd
      obtain ⟨a,ha,eq⟩ := hr v hv hd.2
      refine ⟨_,List.mem_map.mpr ⟨a,ha,rfl⟩,?_⟩
      simpa [repl,hd.1] using eq

end CubicRing
