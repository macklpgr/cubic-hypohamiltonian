import Std
namespace CubicSelections
/- Vertices 6h and 6h+1 are centres. The four leaves follow in row-major
order. Vertices 12 to 15 represent D0, D1, B0, B1, respectively.
The first endpoint of every attachment is a piece, with colour field col.
The colour field is ignored on edges within a tree. -/
structure Edge where
  u : Nat
  v : Nat
  col : Nat

def half (h : Nat) : List Edge :=
  ⟨6*h,6*h+1,0⟩ :: (List.range 4).flatMap fun i =>
    let r := i/2
    let c := i%2
    let l := 6*h+2+i
    [⟨6*h+r,l,0⟩, ⟨12+h,l,r ^^^ c ^^^ (1-h)⟩, ⟨14+c,l,r ^^^ (h*c)⟩]

def selected (bits : Nat) : List Edge :=
  (((half 0 ++ half 1).zipIdx).filter (fun p => bits.testBit p.2)).map Prod.fst

def expand (es : List Edge) (visited : Nat) : Nat :=
  es.foldl (fun seen e =>
    if seen.testBit e.u || seen.testBit e.v then seen ||| (1 <<< e.u) ||| (1 <<< e.v)
    else seen) visited

def flood (es : List Edge) (seen : Nat) : Nat → Nat
  | 0 => seen
  | n+1 => let more := expand es seen
           if more == seen then seen else flood es more n

/-- Cases 0 to 11 delete one tree vertex. Cases 12 + 2i + c
delete a vertex of colour c inside piece 12+i. -/
def valid (d bits : Nat) : Bool :=
  let es := selected bits
  let tree := (List.range 12).all fun v =>
    (es.countP fun e => e.u == v || e.v == v) == (if d == v then 0 else 2)
  let pieces := (List.range 4).all fun i =>
    let count := fun c => es.countP fun e => e.u == 12+i && e.col == c
    if d == 12+2*i then count 0 == 0 && count 1 == 2
    else if d == 13+2*i then count 0 == 2 && count 1 == 0
    else count 0 == count 1 && (count 0 == 1 || count 0 == 2)
  let target := if d < 12 then 65535 - (1 <<< d) else 65535
  tree && pieces && flood es (1 <<< 12) 15 == target

def masks : List Nat :=
[ 32304620, 53984054, 53983921, 53982983, 32304235, 32301533, 29200231, 57072061, 55982525, 48298429, 26046311, 3911527, 56457949, 56457067, 49117931, 56343275, 32304999, 53983677, 32307645, 53981031 ]

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
theorem all_deletions (d : Nat) (hd : d < 20) : ∃ bits, valid d bits = true := by
  have checked : (List.range 20).all (fun i => valid i (masks[i]?.getD 0)) = true := by
    decide +kernel
  exact ⟨_, List.all_eq_true.mp checked d (List.mem_range.mpr hd)⟩
#print axioms all_deletions
end CubicSelections
