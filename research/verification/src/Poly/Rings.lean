import Std
namespace Rings
set_option maxHeartbeats 10000000
set_option maxRecDepth 32768
abbrev Vec := List Int
def dir (x : Vec) (i : Nat) := x[i]?.getD 0
def localData (t x : Vec) (i : Nat) : Int × Int :=
  let a := dir x i
  let u := dir x ((i+5)%6)
  let v := dir x ((i+1)%6)
  let l := a-u-v
  let r := dir t ((i+5)%6)*(a-u)
  let s := (1-dir t i)*(a-v)
  (2*l*a+a^2-r^2-s^2, 2*l+3*a-r-s)
def ray (t x : Vec) : Bool := x.length == 6 && x.any (· != 0) &&
  (List.range 6).all (fun i => (localData t x i).1 == 0)
def per (t x : Vec) : Vec :=
  ((List.range 6).map (fun i => (localData t x i).2)) ++ [-x.sum]
def ok (p : Vec) (bits : Nat) : Bool :=
  (List.range 7).all (fun i => if bits.testBit i then dir p i ≥ 0 else dir p i ≤ 0)
def remains (t : Vec) (l : List Vec) (n : Nat) := l.all (ray t) &&
 ((List.range 64).filter (fun i => !(l.map (per t)).any
   (fun p => ok p i || ok (p.map (fun x => -x)) i))).length == n
def b : Vec := [1,1,0,0,0,0]
def c : Vec := [1,0,0,0,0,1]
def u : Vec := [1,-1,-2,-2,0,0]
def v : Vec := [-2,0,0,1,-1,-2]
def d : Vec := [1,0,0,-2,-2,-1]
def plane : List Vec := [(0,1),(1,0),(1,1),(1,-1),(1,-2),(2,-1)].map
 (fun (a,b) => [a,a,0,b,b,0])
theorem eight :
  remains [0,0,0,0,0,1] [b,u] 59 = true ∧
  remains [0,0,0,0,1,1] [b,c,u] 55 = true ∧
  remains [0,0,0,1,0,1] [b] 60 = true ∧
  remains [0,0,0,1,1,1] [b,c] 56 = true ∧
  remains [0,0,1,0,0,1] ([u,v]++plane) 49 = true ∧
  remains [0,0,1,0,1,1] [b,c,u,d] 54 = true ∧
  remains [0,0,1,1,0,1] plane 51 = true ∧
  remains [0,1,0,1,0,1] [] 64 = true := by decide +kernel
#print axioms eight
end Rings
