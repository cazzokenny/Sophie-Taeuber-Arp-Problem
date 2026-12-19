import Plus.StepChar
namespace Gaps05
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def core (k : Int) : Int := if k=2 then 3 else if k=3 then 2 else 6
def liftOdd (n : Int) : Int := if n%8<4 then n%8 else n%8-8
def decode (r : Nat) (k u v : Int) :=
  if u%2=1 then liftOdd u else core k / liftOdd (r*v)

abbrev Code := Int × Int × Int
def roots (r : Nat) (x t k : Int) : List Int :=
  [0,1,2,3,4,5,6,7].filter fun a => (a*(a-x)-6*k*r*t)%8 == 0

def code (r : Nat) (i j x a b : Int) : Code :=
  (decode r i a (a-x),decode r (i+j) b (b-x),decode r j (a+b-x) (b-a))

def codes (r : Nat) (i j : Int) : List Code :=
  [1,3,5,7].flatMap fun x =>
    [0,1].flatMap fun t =>
      (roots r x t i).flatMap fun a => (roots r x t (i+j)).map (code r i j x a)

def eq3 (a b : Int) : Bool := a%3 == b%3
def ternary (r : Nat) (i j : Int) (c : Code) : Bool :=
  let (a,b,d) := c
  let u := r*(core i/a)
  let v := r*(core (i+j)/b)
  let w := r*(core j/d)
  (eq3 a b && eq3 a d && !eq3 a 0) ||
  (!eq3 a 0 && eq3 v (-a) && eq3 w (-a)) ||
  (!eq3 b 0 && eq3 u (-b) && eq3 w b) ||
  (!eq3 d 0 && eq3 u d && eq3 v d)

def allowed (r : Nat) (i j : Int) (c : Code) : Bool :=
  sign r c.1 == sign r c.2.1 && sign r c.1 == sign r c.2.2 && ternary r i j c

def diagonal (c : Code) : Bool := c.1 == c.2.1 && c.1 == c.2.2

def small (r : Nat) (i j : Int) : Bool :=
  if i=1 ∧ j=1 then r==7 || r==11 || r==19
  else if i=2 ∧ j=2 then r==11 || r==17 || r==19
  else if i=1 then r==13 || r==17
  else r==5 || r==13 || r==17

def casesIJ : List (Int × Int) := [(1,1),(2,2),(1,2),(2,1)]
def residues : List Nat := [1,5,7,11,13,17,19,23]

theorem sieve :
    (residues.all fun r => casesIJ.all fun ij => !small r ij.1 ij.2 ||
       (codes r ij.1 ij.2).all fun c => !(allowed r ij.1 ij.2 c) || diagonal c) = true := by
  decide +kernel
end Gaps05
