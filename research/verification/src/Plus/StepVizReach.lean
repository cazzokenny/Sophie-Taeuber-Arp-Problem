import Plus.StepVizContact
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

abbrev Key := Fin 50
def keys := List.finRange 50
def edge (k : Key) := contacts[k.val]'(show k.val<50 from k.isLt)
def absent (a : Vert) (b : Hor) := !occupied[a.val]!.contains b

def label (c : Contact) (i : Face) : Int :=
  (if i=c.i then 1 else 0)-(if i=c.j then 1 else 0)

def incompatible (e f : Contact) := absent e.a f.b || absent f.a e.b

def run : List Key → List Face → List Face
  | [],S => S
  | k::ks,S =>
    let e := edge k
    run ks (if S.contains e.i then e.j::S else if S.contains e.j then e.i::S else S)

def root (e : Contact) : Face := if e.i≠0 ∧ e.j≠0 then 0 else if e.i≠1 ∧ e.j≠1 then 1 else 2
def good (k : Key) :=
  let e := edge k
  let L := trees[k.val]!
  (L.all fun j => incompatible e (edge j)) &&
    (faces.all fun i => i==e.i || i==e.j || (run L [root e]).contains i)

set_option maxHeartbeats 32000000
set_option maxRecDepth 32768
theorem contactCoeffs : ∀ k i,X (edge k).a i*Y (edge k).b i=label (edge k) i := by
  apply Cert.bothI (U:=keys) (fun k => List.mem_finRange k) allFaces
  decide +kernel

theorem blank :
    (vx.all fun a => vy.all fun b => (!absent a b) ||
      (faces.all fun i => X a i*Y b i==0))=true := by decide +kernel

theorem tests : keys.all good=true := by decide +kernel

theorem initialReach : (faces.all fun i => (run trees[50]! [0]).contains i)=true :=
  by decide +kernel
end Frame09
