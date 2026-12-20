import AssemblyDegree
import AssemblyPlans

namespace Cubic.Assembly
open List Node

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

variable {V : Port → Type} (P : ∀ i : Port, Piece (V i))

def code : Vertex V → Nat
  | .inl x => treeLab x
  | .inr ⟨i,x⟩ => lab i ((P i).col x)

theorem code_lt : ∀ v, code P v < 20 := by
  have a : ∀ t, treeLab t < 20 := by decide
  have b : ∀ i c, lab i c < 20 := by decide
  rintro (t|⟨i,v⟩)
  · exact a t
  · exact b i _

theorem label_tree : ∀ v t, code P v = treeLab t ↔ v = root t := by
  have a : ∀ s t, treeLab s = treeLab t ↔ s = t := by decide
  have b : ∀ i c t, lab i c ≠ treeLab t := by decide
  rintro (s|⟨i,x⟩) t
  · simp [code,root,a]
  · simp [code,root,b]

theorem otherSlot (v : Vertex V) (i : Port) (h : ∀ y : V i, v ≠ inside i y) :
    code P v ≠ left i ∧ code P v ≠ right i := by
  have a : ∀ t i, treeLab t ≠ left i ∧ treeLab t ≠ right i := by decide
  have b : ∀ i j c, i ≠ j → lab j c ≠ left i ∧ lab j c ≠ right i := by decide
  rcases v with t|⟨j,y⟩
  · exact a t i
  · exact b i j _ (by intro e; subst j; exact h y rfl)

variable [∀ i, DecidableEq (V i)]

def alive (i : Port) : Vertex V → List (V i)
  | .inl _ => (P i).vs
  | .inr ⟨j,x⟩ => if h : j = i then (P i).vs.erase (h ▸ x) else (P i).vs

theorem aliveCount (valid : ∀ i, (P i).Valid) (v : Vertex V) (i : Port) (x : V i) :
    ((nodes P).erase v).count (inside i x) = (alive P i v).count x := by
  rw [List.count_erase,ninside P valid]
  rcases v with t|⟨j,y⟩
  · simp [inside,alive]
  · by_cases e : j = i
    · subst j; simp [inside,alive,List.count_erase]
    · simp [inside,alive,e]

theorem rootCount (v : Vertex V) (x : Tree) :
    2 * ((nodes P).erase v).count (root x) = (if code P v = treeLab x then 0 else 2) := by
  simp only [List.count_erase,nroot,label_tree,beq_iff_eq]
  by_cases h : v = root x <;> simp only [h,↓reduceIte]

theorem requestCover (flex : ∀ i, (P i).Flexible) {v : Vertex V} (hv : v ∈ nodes P)
    (i : Port) (ps : Edges Port) (ok : allowed (code P v) i ps = true) :
    (P i).Cover (alive P i v) ps := by
  by_cases e : ∃ x, v = inside i x
  · obtain ⟨x,rfl⟩ := e
    have mem := (inBundle _ _ i x).mp hv
    have lne : ∀ i, left i ≠ right i := by decide
    have spec : ps = [others ((P i).col x)] := by
      cases h : (P i).col x <;> simp [allowed,code,inside,lab,h,Ne.symm (lne i)] at ok ⊢ <;> exact ok
    rw [spec]
    simpa [alive,inside] using (flex i).deletion x mem
  · have out : ∀ x, v ≠ inside i x := fun x eq => e ⟨x,eq⟩
    obtain ⟨a,b⟩ := otherSlot P v i out
    have live : alive P i v = (P i).vs := by
      rcases v with t|⟨j,x⟩
      · rfl
      have ne : j ≠ i := by intro hj; subst j; exact out x rfl
      simp [alive,ne]
    rw [live]
    exact intact _ (flex i) ps (by simpa [allowed,a,b] using ok)

omit [∀ i, DecidableEq (V i)] in
theorem constJoined {R : Edges Node} {L : ∀ i, Edges (V i)} {f : Vertex V → Bool}
    (h : ConstOn (join P R L) f) :
    ConstOn R (f ∘ glue P) ∧ ∀ i, ConstOn (L i) (f ∘ inside i) := by
  constructor
  · intro e he
    exact h (liftE (glue P) e) (mem_append.mpr (.inl (mem_map.mpr ⟨e,he,rfl⟩)))
  · intro i e he
    exact h (liftE (inside i) e) (mem_append.mpr (.inr
      (mem_flatMap.mpr ⟨i,allPorts i,mem_map.mpr ⟨e,he,rfl⟩⟩)))

theorem deletion (valid : ∀ i, (P i).Valid) (flex : ∀ i, (P i).Flexible)
    (v : Vertex V) (hv : v ∈ nodes P) : Ham ((nodes P).erase v) (edges P) := by
  let p := plan (code P v)
  obtain ⟨hs,hw,ht,hb⟩ := correct_spec (p := p) (plan_checked _ (code_lt P v))
  have covers := fun i => requestCover P flex hv i (p.request i) (hb i).1
  unfold Piece.Cover at covers
  let L := fun i => Classical.choose (covers i)
  have hl := fun i => Classical.choose_spec (covers i)
  refine ⟨join P p.chosen L,join_sub P hs (fun i => (hl i).1),?_,?_⟩
  · rintro (t|⟨i,x⟩)
    · exact (degRoot P p.chosen L t).trans ((ht t).1.trans (rootCount P v t).symm)
    · change deg _ (inside i x) = 2 * ((nodes P).erase v).count (inside i x)
      rw [degInside,aliveCount P valid,((hb i).2.1.map (P i).port).count_eq]
      exact (hl i).2.1 x
  · intro f hf
    obtain ⟨c,cs⟩ := constJoined P hf
    have loc := fun i => (hl i).2.2 (f ∘ inside i) (cs i)
    have links : ConstOn p.links (f ∘ glue P) := by
      intro e he
      rcases mem_append.mp he with a|b
      · exact c e a
      · obtain ⟨i,_,h⟩ := mem_flatMap.mp b
        obtain ⟨q,hq,rfl⟩ := mem_map.mp h
        exact (loc i).1 q hq
    have reaches : ∀ x ∈ (nodes P).erase v, ∃ y ∈ p.walk, f x = (f ∘ glue P) y := by
      rintro (t|⟨i,x⟩) hx
      · have ne := ((nodesND P valid).mem_erase_iff.mp hx).1
        exact ⟨tree t,(ht t).2 (fun eq => ne ((label_tree P v t).mp eq).symm),rfl⟩
      · have here : x ∈ alive P i v := List.count_pos_iff.mp
          (by rw [← aliveCount P valid]; exact List.count_pos_iff.mpr hx)
        obtain ⟨j,hj,eq⟩ := (loc i).2 x here
        exact ⟨pin i j,(hb i).2.2 j hj,eq⟩
    intro x hx y hy
    obtain ⟨u,hu,eu⟩ := reaches x hx
    obtain ⟨w,hv',ew⟩ := reaches y hy
    exact eu.trans ((chainConst _ _ links _ hw u hu w hv').trans ew.symm)
#print axioms deletion
end Cubic.Assembly
