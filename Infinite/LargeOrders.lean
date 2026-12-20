import Orders
import Assembly

namespace Cubic

private structure Sized (g : ℕ) where
  V : Type
  eq : DecidableEq V
  P : Piece V
  good : @Piece.Good V eq P g

private theorem assembleFour {g : ℕ} (A B C D : Sized g)
    (sharp : @Piece.Sharp B.V B.eq B.P g) :
    ExistsGraph (12 + A.P.vs.length + B.P.vs.length + C.P.vs.length + D.P.vs.length) g := by
  let select (i : Port) : Sized g :=
    if i = 0 then A else if i = 1 then B else if i = 2 then C else D
  exact @assemble (fun i => (select i).V) (fun i => (select i).eq) g
    (fun i => (select i).P) (fun i => (select i).good) sharp

private theorem countFour (M T r a b n : ℕ) (hm : 1 ≤ M) (hT : 1 ≤ T)
    (total : 4+2*r+2*((M+a)*T+M*T+M*T+(M+b)*(T+1)) = n) :
    12 + (2*(M+a)*T - 2 + 0) + (2*M*T - 2 + 2*r) +
      (2*M*T - 2 + 0) + (2*(M+b)*(T+1) - 2 + 0) = n := by
  have p0 : 0 < (M+a)*T := Nat.mul_pos (by omega) hT
  have p1 : 0 < M*T := Nat.mul_pos hm hT
  have p3 : 0 < (M+b)*(T+1) := Nat.mul_pos (by omega) (by omega)
  simp only [Nat.mul_assoc]
  omega

/-- All four rings have prescribed edges. The assembly uses only the Sharp
witness of D₀, the second piece. Only D₀ receives extra rung vertices. -/
theorem general_of_pieces
    (supply : ∀ m t g : ℕ, 4 ≤ g → 1024*2^(max g 8) ≤ m →
      3*(1+⌈60*Real.log m⌉₊)+3 ≤ t → ∀ special : Bool,
      ∃ (V : Type) (_ : DecidableEq V) (P : Piece V),
        P.Good g ∧ (special = true → P.Sharp g) ∧
        P.vs.length = 2*m*t - 2 + (if special then 2*(6-g) else 0))
    (n g : ℕ) (hn : 2^64 ≤ n) (he : Even n) (lo : 4 ≤ g)
    (hg : (g : ℝ) ≤ CubicOrders.lg n - CubicOrders.lg (CubicOrders.lg n) - 24) :
    ExistsGraph n g := by
  let M := 1024*2^(max g 8)
  let T := ⌈200*CubicOrders.lg n⌉₊
  have hm : 1 ≤ M := by unfold M; exact Nat.succ_le_of_lt (by positivity)
  obtain ⟨enough,a,b,hb,haN,hbN,total⟩ :=
    CubicOrders.parameters n g (6-g) hn he (by omega) hg
  change M+a < n at haN
  change M+b < n at hbN
  change b < T at hb
  change 4+2*(6-g)+2*((M+a)*T+M*T+M*T+(M+b)*(T+1)) = n at total
  have hT : 1 ≤ T := Nat.succ_le_of_lt (Nat.zero_lt_of_lt hb)
  have t0 : 3*(1+⌈60*Real.log (M+a : ℕ)⌉₊)+3 ≤ T := enough (M+a) (hm.trans (Nat.le_add_right M a)) haN.le
  have t1 : 3*(1+⌈60*Real.log M⌉₊)+3 ≤ T := enough M hm ((Nat.le_add_right M a).trans haN.le)
  have t3 : 3*(1+⌈60*Real.log (M+b : ℕ)⌉₊)+3 ≤ T+1 :=
    (enough (M+b) (hm.trans (Nat.le_add_right M b)) hbN.le).trans (Nat.le_succ _)
  obtain ⟨V0,e0,P0,h0,_,l0⟩ := supply (M+a) T g lo (Nat.le_add_right M _) t0 false
  obtain ⟨V1,e1,P1,h1,sh,l1⟩ := supply M T g lo le_rfl t1 true
  obtain ⟨V2,e2,P2,h2,_,l2⟩ := supply M T g lo le_rfl t1 false
  obtain ⟨V3,e3,P3,h3,_,l3⟩ := supply (M+b) (T+1) g lo (Nat.le_add_right M _) t3 false
  have ord : 12 + P0.vs.length + P1.vs.length + P2.vs.length + P3.vs.length = n := by
    rw [l0,l1,l2,l3]
    exact countFour M T (6-g) a b n hm hT total
  rw [← ord]
  exact assembleFour ⟨V0,e0,P0,h0⟩ ⟨V1,e1,P1,h1⟩ ⟨V2,e2,P2,h2⟩ ⟨V3,e3,P3,h3⟩ (sh rfl)

#print axioms general_of_pieces
end Cubic
