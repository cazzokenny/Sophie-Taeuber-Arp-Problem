import Poly.FrameData
import Poly.Lengths
namespace Poly.Frame
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

abbrev Rect := Nat × Nat × Nat × Nat
def D : Nat := 4435200
def oct (p : Rect) := p.2.2.1
def height (p : Rect) := p.2.2.2
def checkTile (p : Rect) : Bool :=
  p.1 + oct p ≤ D && p.2.1 + height p ≤ D && 24 * oct p * height p == D*D
def apart (p q : Rect) : Prop := p.1 + oct p ≤ q.1 ∨ q.1 + oct q ≤ p.1 ∨
  p.2.1 + height p ≤ q.2.1 ∨ q.2.1 + height q ≤ p.2.1
instance (p q) : Decidable (apart p q) := by unfold apart; infer_instance
theorem seed : coords.length = 24 ∧ coords.all checkTile = true ∧
    coords.Pairwise apart ∧ ((coords.map oct) ++ (coords.map height)).Nodup ∧
    coords.map oct = Lengths.seed.map (275*·) := by decide +kernel

def grad (u : List Int) := hEdge.map (fun (a,b) => u[b]! - u[a]!)
def T := potentials.map grad
def idx : List Nat := List.range 25
def ints : List Nat := (List.range 24).map (·+1)
def nodes : List Nat := List.range 14
def entry (i j : Nat) : Int := if i = 25 then 0 else T[i]![j]!
def coeff (e : Nat × Nat) (v : Nat) : Int :=
  (if e.2 = v then 1 else 0) - (if e.1 = v then 1 else 0)
def col (l : List (Nat × Nat)) (j : Nat) := l.map (fun e => coeff e j)
def dot : List Int → List Int → Int
 | a::l,b::r => a*b + dot l r
 | _,_ => 0
def matrices : Bool :=
  idx.all (fun i =>
    (idx.all fun j => entry i j == entry j i) &&
    (nodes.all fun k => dot T[i]! (col hEdge k) == 296350 * coeff hEdge[i]! k)) &&
  nodes.all (fun i => (List.range 13).all fun j => dot (col hEdge i) (col vEdge j) == 0)
theorem projection : matrices = true ∧ entry 0 0 = 161215 ∧ Nat.gcd 296350 161215 = 5 :=
  by decide +kernel

def alpha (i : Nat) : Int := entry i 0
def both := ints ++ [25]
def witnessProduct (h : Nat) : Int :=
  ((both.filter (· != h)).map fun j => alpha h - alpha j).foldl (· * ·) 1
def f : List Int := 0 :: ints.map witnessProduct
def differences (i j : Nat) : List Nat :=
  (alpha i-alpha j).natAbs :: (ints.map fun h =>
    (f[h]!*(entry i h-entry j h)).natAbs)
def common : List Nat → Nat
 | [] => 0
 | a::l => a.gcd (common l)
def cap : Nat := 34927200000
def testRow (i : Nat) : Bool :=
  both.all fun j => decide (i < j → common (differences i j) ∣ cap)
theorem gcdCheck : ints.all testRow = true := by decide +kernel

theorem divides_common (q : Nat) (l : List Nat) (H : ∀ v ∈ l, q ∣ v) :
    q ∣ common l := by
  induction l with
  | nil => exact Nat.dvd_zero _
  | cons a l ih =>
    rw [List.forall_mem_cons] at H
    exact Nat.dvd_gcd H.1 (ih H.2)

/-- The prime-divisor property is the only input needed about q. -/
def PrimeDiv (q : Nat) := ∀ a b : Nat, q ∣ a*b → q ∣ a ∨ q ∣ b
theorem avoid (q : Nat) (hp : PrimeDiv q) (big : 24 < q) : ¬ q ∣ cap := by
  have aux (n : Nat) (lo : 0 < n) (hi : n ≤ 11) : ¬q ∣ n :=
    fun h => by have := Nat.le_of_dvd lo h; omega
  have h2 := aux 2 (by decide) (by decide)
  have h3 := aux 3 (by decide) (by decide)
  have h5 := aux 5 (by decide) (by decide)
  have h7 := aux 7 (by decide) (by decide)
  have h11 := aux 11 (by decide) (by decide)
  rw [show cap = 2*2*2*2*2*2*2*2*3*3*3*3*5*5*5*5*5*7*7*11 by decide]
  intro h
  repeat' first | exact h2 h | exact h3 h | exact h5 h | exact h7 h | exact h11 h | rcases hp _ _ h with h | h

theorem noCollision (q i j : Nat) (hp : PrimeDiv q) (big : 24 < q)
    (hi : i ∈ ints) (hj : j ∈ both) (lt : i < j) :
    ¬ (∀ v ∈ differences i j, q ∣ v) := by
  intro h
  have d := List.all_eq_true.mp gcdCheck i hi
  have e := of_decide_eq_true (List.all_eq_true.mp d j hj)
  exact avoid q hp big (Nat.dvd_trans (divides_common q _ h) (e lt))
#print axioms seed
#print axioms projection
#print axioms noCollision
end Poly.Frame
