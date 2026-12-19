import Seed20
namespace Bag
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

-- Orientations put smaller labels first. The lists are sorted by label pair.
def ext124 : List Pair := [
  (0,54), (0,2), (0,82), (26,3), (27,9), (1,2), (1,4),
  (1,5), (55,4), (2,3), (3,48), (20,4), (25,11), (53,5),
  (5,76), (83,8), (81,6), (6,10), (6,104), (7,8), (7,10),
  (7,11), (110,8), (111,9), (9,10), (11,109)]
def inside124 : List Pair := [
  (28,12), (29,12), (30,12), (31,13), (32,13), (33,13), (34,14),
  (35,14), (36,14), (37,15), (38,15), (39,15), (31,16), (34,16),
  (37,16), (28,17), (35,17), (38,17), (29,18), (32,18), (39,18),
  (30,19), (33,19), (36,19), (36,20), (39,20), (26,21), (33,21),
  (38,21), (27,22), (32,22), (35,22), (27,23), (30,23), (37,23),
  (26,24), (29,24), (34,24), (28,25), (31,25), (56,40), (57,40),
  (58,40), (59,41), (60,41), (61,41), (62,42), (63,42), (64,42),
  (65,43), (66,43), (67,43), (59,44), (62,44), (65,44), (56,45),
  (63,45), (66,45), (57,46), (60,46), (67,46), (58,47), (61,47),
  (64,47), (64,48), (67,48), (54,49), (61,49), (66,49), (55,50),
  (60,50), (63,50), (55,51), (58,51), (65,51), (54,52), (57,52),
  (62,52), (56,53), (59,53), (84,68), (85,68), (86,68), (87,69),
  (88,69), (89,69), (90,70), (91,70), (92,70), (93,71), (94,71),
  (95,71), (87,72), (90,72), (93,72), (84,73), (91,73), (94,73),
  (85,74), (88,74), (95,74), (86,75), (89,75), (92,75), (92,76),
  (95,76), (82,77), (89,77), (94,77), (83,78), (88,78), (91,78),
  (83,79), (86,79), (93,79), (82,80), (85,80), (90,80), (84,81),
  (87,81), (112,96), (113,96), (114,96), (115,97), (116,97), (117,97),
  (118,98), (119,98), (120,98), (121,99), (122,99), (123,99), (115,100),
  (118,100), (121,100), (112,101), (119,101), (122,101), (113,102), (116,102),
  (123,102), (114,103), (117,103), (120,103), (120,104), (123,104), (110,105),
  (117,105), (122,105), (111,106), (116,106), (119,106), (111,107), (114,107),
  (121,107), (110,108), (113,108), (118,108), (112,109), (115,109)]
def edges124 : List Pair := ext124 ++ inside124

def adj124 (x : Nat) : List Nat :=
  edges124.filterMap (fun (a,b) => if a == x then some b else if b == x then some a else none)

def label124 (x : Nat) : Nat :=
  if x < 12 then [0,2,4,5,7,9,12,13,15,16,17,18][x]?.getD 0
  else [6,1,8,3,11,10,19,14][(x-12)/14]?.getD 0

def collapse (e : Pair) : Pair := (label124 e.1, label124 e.2)
def tag (pick : Pair → Bool) (e : Pair) : Marked := (collapse e, pick e)

private theorem forget (pick : Pair → Bool) (L : List Pair) :
    live (L.map (tag pick)) = (L.filter pick).map collapse := by
  induction L with
  | nil => rfl
  | cons e es ih =>
    unfold live tag at *
    cases h : pick e <;> simp [h, ih]

private theorem valid :
    (∀ i ∈ List.range 20, i ∈ (List.range 124).map label124) ∧
    (∀ i ∈ List.range 20, pairs20.any (incident i) = false →
        ((List.range 124).map label124).count i = 1) ∧
    (∀ p ∈ pairs20, ((List.range 124).map label124).count p.1 =
                   ((List.range 124).map label124).count p.2) ∧
    (∀ e ∈ ext124, (collapse e).1 ≠ (collapse e).2) ∧
    (∀ e ∈ inside124, collapse e ∈ pairs20) := by decide +kernel

-- A Hamilton cycle would give a subset of edges with each vertex appearing
-- twice among its endpoints and an edge across every nonconstant cut.
theorem nonHamiltonian124 (pick : Pair → Bool)
    (twice : ((edges124.filter pick).flatMap ends).Perm (List.range 124 ++ List.range 124))
    (conn : ∀ f : Nat → Bool, ∀ u ∈ List.range 124, ∀ v ∈ List.range 124, f u ≠ f v →
      ∃ e ∈ edges124.filter pick, f e.1 ≠ f e.2) : False := by
  have h : ext124.map (tag pick) = outside20
      (pick (0,54)) (pick (0,2)) (pick (0,82)) (pick (26,3)) (pick (27,9))
      (pick (1,2)) (pick (1,4)) (pick (1,5)) (pick (55,4)) (pick (2,3))
      (pick (3,48)) (pick (20,4)) (pick (25,11)) (pick (53,5)) (pick (5,76))
      (pick (83,8)) (pick (81,6)) (pick (6,10)) (pick (6,104)) (pick (7,8))
      (pick (7,10)) (pick (7,11)) (pick (110,8)) (pick (111,9)) (pick (9,10))
      (pick (11,109)) := by rfl
  have hfalse : ¬ Realizes 20 pairs20 (ext124.map (tag pick))
      (List.range 124) label124 (edges124.filter pick)
      ((inside124.filter pick).map collapse) := by
    rw [h]
    apply obstruction20
  obtain ⟨cov,one,balanced,noLoops,good⟩ := valid
  apply hfalse
  refine ⟨(fun i hi => cov i (List.mem_range.mpr hi)),
          (fun i hi => one i (List.mem_range.mpr hi)), balanced, ?_, ?_, ?_, twice, conn⟩
  · intro t ht
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
    exact noLoops e he
  · intro t ht
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
    exact good e (List.mem_filter.mp he).1
  · rw [forget]
    unfold edges124
    rw [List.filter_append, List.map_append]
    rfl

#print axioms nonHamiltonian124
end Bag
