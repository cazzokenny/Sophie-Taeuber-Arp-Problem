import TableBounds
open Linear78 Search74
namespace Window80
set_option maxHeartbeats 1800000

/-- Keep just the selected coefficient and the sum of absolute
values of all other coefficients. -/
def select : Vec → Nat → Int × Int
  | [],_ => (0,0)
  | a::v,0 => (a,mass v)
  | a::v,j+1 =>
    let t := select v j
    (t.1,(a.natAbs:Int)+t.2)

theorem project {u : Nat → Int} {s : Int} (h : Inside s u) (x : Vec) (j : Nat) :
    value u x≤(select x j).1*u j+(select x j).2*(s-1) := by
  induction x generalizing u j with
  | nil => simp [select,value]
  | cons a x ih =>
    have t : Inside s (fun i => u (i+1)) := fun i => h (i+1)
    cases j with
    | zero =>
      simp only [select,value]
      have := valBound t x;omega
    | succ j =>
      have := ih t j
      have w := termBound (h 0).1 (h 0).2 a
      simp only [select,value];grind

structure Bound where
  a : Int
  b : Int
  d : Int
  deriving Repr

/-- The row states that a*x + b*s is at least d. -/
def reduce (p : Line) (j : Nat) : Bound :=
  let t := select p.f.a j
  ⟨t.1,p.f.c+t.2,p.slack+t.2⟩

def satisfies (s x : Int) (l : Bound) := l.d≤l.a*x+l.b*s

theorem reduced {u : Nat → Int} {s : Int} {p : Line} (h : Inside s u) (m : Holds s u p)
    (j : Nat) : satisfies s (u j) (reduce p j) := by
  have := project h p.f.a j
  unfold Holds eval at m
  simp only [satisfies,reduce];grind

abbrev Slab := Nat × Proof × Proof
abbrev Fence := Bound × Bound

def excludes (s : Int) (p : Fence) :=
  let a := p.1
  let b := p.2
  decide (0<a.a ∧ b.a<0 ∧ (b.b*s-b.d)/(-b.a)< -((a.b*s-a.d)/a.a))

theorem gap {s x : Int} {a b : Bound} (l : satisfies s x a) (h : satisfies s x b)
    (z : excludes s (a,b)=true) : False := by
  simp only [excludes,decide_eq_true_eq] at z
  obtain ⟨t,w,e⟩ := z
  unfold satisfies at l h
  have p : -x≤(a.b*s-a.d)/a.a := Int.le_ediv_of_mul_le t (by grind)
  have q : x≤(b.b*s-b.d)/(-b.a) := Int.le_ediv_of_mul_le (by omega) (by grind)
  omega

def prepareOne (r k : Nat) (X : Table) (S : List Site) (b : Slab) : Option Fence := do
  let a ← combine r k X S b.2.1
  let d ← combine r k X S b.2.2
  return (reduce a b.1, reduce d b.1)

def contradicts (r k : Nat) (X : Table) (L : List Slab) :=
  let S := sites X
  let fences := L.filterMap (prepareOne r k X S)
  (List.range 168).all fun j => fences.any (excludes (3*(j+1) : Nat))

def Target (s : Nat) := 0<s ∧ 3∣s ∧ s≤504

theorem index {s : Nat} (t : Target s) : ∃j∈List.range 168,s=3*(j+1) := by
  obtain ⟨h,⟨a,rfl⟩,m⟩ := t
  exact ⟨a-1,List.mem_range.mpr (by omega),by omega⟩

/-- A zero label is a box contradiction. A nonempty list of projected
pairs can also certify that no positive multiple of three through 504 fits. -/
inductive Witness where
  | direct (p : Proof)
  | interval (pairs : List Slab)

def accepted (r : Nat) (X : Table) : Witness → Bool
  | .direct p => verify 504 r 9 X p
  | .interval pairs => contradicts r 9 X pairs

#print axioms gap
end Window80
