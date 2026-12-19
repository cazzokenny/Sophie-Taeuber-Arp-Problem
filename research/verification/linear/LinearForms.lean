import Std

/- Homogeneous linear forms in the side length and in the junction
coordinates. A row carries a guaranteed integer lower bound. -/
namespace Linear78
set_option maxHeartbeats 1200000

abbrev Vec := List Int

def axpy (m : Int) : Vec → Vec → Vec
  | [],y => y
  | x::xs,[] => m*x::axpy m xs []
  | x::xs,y::ys => (m*x+y)::axpy m xs ys

def value (u : Nat → Int) : Vec → Int
  | [] => 0
  | x::xs => x*u 0+value (fun i => u (i+1)) xs

def mass : Vec → Int
  | [] => 0
  | x::xs => (x.natAbs:Int)+mass xs

def basis : Nat → Int → Vec
  | 0,k => [k]
  | n+1,k => 0::basis n k

theorem valBasis (u : Nat → Int) (n : Nat) (k : Int) :
    value u (basis n k)=k*u n := by
  induction n generalizing u with
  | zero => simp [basis,value]
  | succ n ih => simp [basis,value,ih]

theorem valAdd (u : Nat → Int) (m : Int) (x y : Vec) :
    value u (axpy m x y)=m*value u x+value u y := by
  induction x generalizing y u with
  | nil => simp [axpy,value]
  | cons a x ih =>
    cases y with
    | nil => simp only [axpy,value,ih]; grind
    | cons b y => simp only [axpy,value,ih]; grind

theorem termBound {s v : Int} (lo : -s<v) (hi : v<s) (x : Int) :
    x*v≤(x.natAbs:Int)*(s-1) := by
  by_cases e : 0≤x
  · rw [show (x.natAbs:Int)=x by omega]
    exact Int.mul_le_mul_of_nonneg_left (by omega) e
  rw [show (x.natAbs:Int)= -x by omega]
  have := Int.mul_le_mul_of_nonneg_left (show -v≤s-1 by omega) (show 0≤ -x by omega)
  grind

def Inside (s : Int) (u : Nat → Int) := ∀j,-s<u j ∧ u j<s

theorem valBound {u : Nat → Int} {s : Int} (h : Inside s u) (x : Vec) :
    value u x≤mass x*(s-1) := by
  induction x generalizing u with
  | nil => simp [value,mass]
  | cons a x ih =>
    have := ih (u:=fun i => u (i+1)) (fun i => h (i+1))
    have z := termBound (h 0).1 (h 0).2 a
    simp only [value,mass];grind

structure Form where
  c : Int
  a : Vec
  deriving Repr, DecidableEq

def fixed (c : Int) : Form := ⟨c,[]⟩
def coord (j : Nat) (k : Int) : Form := ⟨0,basis j k⟩
def plus (x y : Form) : Form := ⟨x.c+y.c,axpy 1 x.a y.a⟩
def sub (x y : Form) : Form := ⟨x.c-y.c,axpy (-1) y.a x.a⟩
def times (m : Int) (x : Form) : Form :=
  if m=0 then fixed 0 else ⟨m*x.c,axpy m x.a []⟩
def eval (s : Int) (u : Nat → Int) (x : Form) := x.c*s+value u x.a

variable (s : Int) (u : Nat → Int) (x y : Form) (m : Int)

@[simp] theorem valFixed : eval s u (fixed m)=m*s := by simp [eval,fixed,value]
@[simp] theorem valCoord (j : Nat) : eval s u (coord j m)=m*u j := by simp [eval,coord,valBasis]
@[simp] theorem valPlus : eval s u (plus x y)=eval s u x+eval s u y := by
  simp only [eval,plus,valAdd];grind
@[simp] theorem valSub : eval s u (sub x y)=eval s u x-eval s u y := by
  simp only [eval,sub,valAdd];grind
@[simp] theorem valTimes : eval s u (times m x)=m*eval s u x := by
  unfold times
  split
  · subst m;simp
  simp only [eval,valAdd,value];grind

structure Line where
  f : Form
  slack : Int
  deriving Repr, DecidableEq

def zero : Line := ⟨fixed 0,0⟩
def Holds (s : Int) (u : Nat → Int) (x : Line) := x.slack≤eval s u x.f
def merge (m : Int) (x y : Line) : Line :=
  ⟨⟨m*x.f.c+y.f.c,axpy m x.f.a y.f.a⟩, m*x.slack+y.slack⟩

theorem holdsZero : Holds s u zero := by simp [Holds,zero]

variable {s : Int} {u : Nat → Int}
theorem positiveSum {p q : Line} {a : Int} (j : 0≤a)
    (h : Holds s u p) (l : Holds s u q) : Holds s u (merge a p q) := by
  have w := Int.mul_le_mul_of_nonneg_left h j
  unfold Holds at l ⊢
  simp only [eval,merge,valAdd] at w l ⊢;grind

/-- Zero denotes an unrestricted side. The maximum of the final
one-variable expression is at side one or at the finite upper endpoint. -/
def Range (n : Nat) (s : Int) := 0<s ∧ (n=0 ∨ s≤(n:Int))

def bad (n : Nat) (p : Line) : Bool :=
  let b := mass p.f.a
  let a := p.f.c+b
  decide (p.f.c<p.slack ∧ (a≤0 ∨ (0<n ∧ (n:Int)*a<p.slack+b)))

theorem impossible {n : Nat} {p : Line} (j : Range n s)
    (h : Inside s u) (v : Holds s u p) (l : bad n p=true) : False := by
  have m := valBound h p.f.a
  unfold Holds eval at v
  have a := j.1
  simp only [bad,decide_eq_true_eq] at l
  rcases l with ⟨z,w|⟨g,b⟩⟩
  · have := Int.mul_le_mul_of_nonneg_right w (show 0≤s-1 by omega)
    grind
  have hn : s≤(n:Int) := j.2.resolve_left (by omega)
  by_cases t : 0≤p.f.c+mass p.f.a
  · have := Int.mul_le_mul_of_nonneg_right hn t
    grind
  have := Int.mul_le_mul_of_nonneg_right (show p.f.c+mass p.f.a≤0 by omega) (show 0≤s-1 by omega)
  grind

#print axioms impossible
end Linear78
