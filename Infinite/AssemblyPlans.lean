import AssemblyPlanDef
namespace Cubic.Assembly
open Node
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
def cases20 : List Plan := [
  ⟨49729456, [[(1, 2)], [(1, 2)], [(1, 3)], [(0, 2), (1, 3)]],
   [tree 1, tree 2, tree 3, pin 1 2, pin 1 1, tree 4, pin 0 2, pin 0 1, tree 9, pin 3 0, pin 3 2, tree 6, tree 10, tree 7, tree 11, pin 3 3, pin 3 1, tree 8, pin 2 1, pin 2 3, tree 5]⟩,
  ⟨64831397, [[(2, 3)], [(0, 2), (1, 3)], [(0, 2)], [(0, 2), (1, 3)]],
   [tree 0, pin 1 0, pin 1 2, tree 3, tree 2, tree 1, tree 5, pin 1 3, pin 1 1, tree 4, pin 0 2, pin 0 3, tree 11, pin 3 3, pin 3 1, tree 8, tree 7, tree 10, tree 9, pin 3 0, pin 3 2, tree 6, pin 2 2, pin 2 0]⟩,
  ⟨24509214, [[(0, 1), (2, 3)], [(1, 3)], [(0, 1), (2, 3)], [(1, 2)]],
   [tree 0, tree 2, tree 3, pin 0 0, pin 0 1, tree 9, tree 10, tree 7, tree 11, pin 0 3, pin 0 2, tree 4, pin 1 1, pin 1 3, tree 5, pin 2 3, pin 2 2, tree 6, pin 3 2, pin 3 1, tree 8, pin 2 1, pin 2 0]⟩,
  ⟨24509566, [[(0, 1), (2, 3)], [(2, 3)], [(0, 1), (2, 3)], [(1, 2)]],
   [tree 0, tree 2, tree 1, tree 4, pin 0 2, pin 0 3, tree 11, tree 7, tree 10, tree 9, pin 0 1, pin 0 0, tree 3, pin 1 2, pin 1 3, tree 5, pin 2 3, pin 2 2, tree 6, pin 3 2, pin 3 1, tree 8, pin 2 1, pin 2 0]⟩,
  ⟨24501469, [[(0, 1), (2, 3)], [(0, 2)], [(0, 1), (2, 3)], [(1, 2)]],
   [tree 0, pin 1 0, pin 1 2, tree 3, pin 0 0, pin 0 1, tree 9, tree 10, tree 7, tree 11, pin 0 3, pin 0 2, tree 4, tree 1, tree 5, pin 2 3, pin 2 2, tree 6, pin 3 2, pin 3 1, tree 8, pin 2 1, pin 2 0]⟩,
  ⟨49735795, [[(1, 2)], [(0, 3)], [(1, 3)], [(0, 2), (1, 3)]],
   [tree 0, tree 2, tree 1, tree 4, pin 0 2, pin 0 1, tree 9, pin 3 0, pin 3 2, tree 6, tree 10, tree 7, tree 11, pin 3 3, pin 3 1, tree 8, pin 2 1, pin 2 3, tree 5, pin 1 3, pin 1 0]⟩,
  ⟨49735035, [[(0, 1)], [(0, 2), (1, 3)], [(1, 3)], [(0, 2), (1, 3)]],
   [tree 0, tree 2, tree 1, tree 4, pin 1 1, pin 1 3, tree 5, pin 2 3, pin 2 1, tree 8, pin 3 1, pin 3 3, tree 11, tree 7, tree 10, tree 6, pin 3 2, pin 3 0, tree 9, pin 0 1, pin 0 0, tree 3, pin 1 2, pin 1 0]⟩,
  ⟨64828077, [[(0, 3)], [(0, 3)], [(0, 2)], [(0, 2), (1, 3)]],
   [tree 0, pin 1 0, pin 1 3, tree 5, tree 1, tree 2, tree 3, pin 0 0, pin 0 3, tree 11, pin 3 3, pin 3 1, tree 8, tree 7, tree 10, tree 9, pin 3 0, pin 3 2, tree 6, pin 2 2, pin 2 0]⟩,
  ⟨24501181, [[(0, 1), (2, 3)], [(0, 1)], [(0, 1), (2, 3)], [(1, 2)]],
   [tree 0, pin 1 0, pin 1 1, tree 4, pin 0 2, pin 0 3, tree 11, tree 7, tree 10, tree 9, pin 0 1, pin 0 0, tree 3, tree 2, tree 1, tree 5, pin 2 3, pin 2 2, tree 6, pin 3 2, pin 3 1, tree 8, pin 2 1, pin 2 0]⟩,
  ⟨64820590, [[(0, 3)], [(1, 2)], [(0, 2)], [(0, 2), (1, 3)]],
   [tree 0, tree 2, tree 1, tree 4, pin 1 1, pin 1 2, tree 3, pin 0 0, pin 0 3, tree 11, pin 3 3, pin 3 1, tree 8, tree 7, tree 10, tree 9, pin 3 0, pin 3 2, tree 6, pin 2 2, pin 2 0]⟩,
  ⟨64845163, [[(0, 3)], [(0, 2), (1, 3)], [(2, 3)], [(0, 2), (1, 3)]],
   [tree 0, tree 2, tree 1, tree 4, pin 1 1, pin 1 3, tree 5, pin 2 3, pin 2 2, tree 6, pin 3 2, pin 3 0, tree 9, tree 10, tree 7, tree 8, pin 3 1, pin 3 3, tree 11, pin 0 3, pin 0 0, tree 3, pin 1 2, pin 1 0]⟩,
  ⟨49721269, [[(1, 2)], [(0, 2), (1, 3)], [(0, 1)], [(0, 2), (1, 3)]],
   [tree 0, pin 1 0, pin 1 2, tree 3, tree 2, tree 1, tree 5, pin 1 3, pin 1 1, tree 4, pin 0 2, pin 0 1, tree 9, pin 3 0, pin 3 2, tree 6, tree 10, tree 7, tree 11, pin 3 3, pin 3 1, tree 8, pin 2 1, pin 2 0]⟩,
  ⟨60355947, [[(0, 3)], [(0, 2), (1, 3)], [(1, 3)], [(0, 3)]],
   [tree 0, tree 2, tree 1, tree 4, pin 1 1, pin 1 3, tree 5, pin 2 3, pin 2 1, tree 8, tree 7, tree 10, tree 9, pin 3 0, pin 3 3, tree 11, pin 0 3, pin 0 0, tree 3, pin 1 2, pin 1 0]⟩,
  ⟨54777814, [[(1, 3)], [(1, 2)], [(0, 1), (2, 3)], [(1, 3)]],
   [tree 0, tree 2, tree 3, pin 1 2, pin 1 1, tree 4, tree 1, tree 5, pin 2 3, pin 2 2, tree 6, tree 10, tree 9, pin 0 1, pin 0 3, tree 11, pin 3 3, pin 3 1, tree 8, pin 2 1, pin 2 0]⟩,
  ⟨52287446, [[(1, 3)], [(1, 2)], [(0, 1), (2, 3)], [(2, 3)]],
   [tree 0, tree 2, tree 3, pin 1 2, pin 1 1, tree 4, tree 1, tree 5, pin 2 3, pin 2 2, tree 6, pin 3 2, pin 3 3, tree 11, pin 0 3, pin 0 1, tree 9, tree 10, tree 7, tree 8, pin 2 1, pin 2 0]⟩,
  ⟨45297589, [[(1, 2)], [(0, 2), (1, 3)], [(0, 2)], [(0, 3)]],
   [tree 0, pin 1 0, pin 1 2, tree 3, tree 2, tree 1, tree 5, pin 1 3, pin 1 1, tree 4, pin 0 2, pin 0 1, tree 9, pin 3 0, pin 3 3, tree 11, tree 7, tree 10, tree 6, pin 2 2, pin 2 0]⟩,
  ⟨7796075, [[(0, 3)], [(0, 2), (1, 3)], [(1, 3)], [(1, 2)]],
   [tree 0, tree 2, tree 1, tree 4, pin 1 1, pin 1 3, tree 5, pin 2 3, pin 2 1, tree 8, pin 3 1, pin 3 2, tree 6, tree 10, tree 7, tree 11, pin 0 3, pin 0 0, tree 3, pin 1 2, pin 1 0]⟩,
  ⟨11392982, [[(1, 3)], [(1, 2)], [(0, 1), (2, 3)], [(0, 2)]],
   [tree 0, tree 2, tree 3, pin 1 2, pin 1 1, tree 4, tree 1, tree 5, pin 2 3, pin 2 2, tree 6, pin 3 2, pin 3 0, tree 9, pin 0 1, pin 0 3, tree 11, tree 7, tree 8, pin 2 1, pin 2 0]⟩,
  ⟨22884277, [[(1, 2)], [(0, 2), (1, 3)], [(0, 2)], [(1, 2)]],
   [tree 0, pin 1 0, pin 1 2, tree 3, tree 2, tree 1, tree 5, pin 1 3, pin 1 1, tree 4, pin 0 2, pin 0 1, tree 9, tree 10, tree 7, tree 8, pin 3 1, pin 3 2, tree 6, pin 2 2, pin 2 0]⟩,
  ⟨15980502, [[(1, 3)], [(1, 2)], [(0, 1), (2, 3)], [(0, 1)]],
   [tree 0, tree 2, tree 3, pin 1 2, pin 1 1, tree 4, tree 1, tree 5, pin 2 3, pin 2 2, tree 6, tree 10, tree 7, tree 11, pin 0 3, pin 0 1, tree 9, pin 3 0, pin 3 1, tree 8, pin 2 1, pin 2 0]⟩]

def plan (d : Nat) : Plan := cases20[d]?.getD ⟨0,[],[]⟩
theorem plan_checked (d : Nat) (hd : d < 20) : (plan d).correct d = true := by
  have all : (List.range 20).all (fun j => (plan j).correct j) = true := by decide +kernel
  exact List.all_eq_true.mp all d (List.mem_range.mpr hd)
end Cubic.Assembly
