import Plus.StepVizData
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

open Poly
abbrev Vert := Fin 14
abbrev Hor := Fin 13
def vx := List.finRange 14
def vy := List.finRange 13
def X (a : Vert) (i : Face) := Frame.coeff Frame.hEdge[i.val]! a.val
def Y (a : Hor) (i : Face) := Frame.coeff Frame.vEdge[i.val]! a.val
def col (a : Face) (i : Face) := Frame.entry i.val a.val
def oth (a : Face) (i : Face) := (if i=a then (296350:Int) else 0)-col a i

def timesZ {I : Type} (L : List I) (u v : I → Int) := (L.map fun i => u i*v i).sum

namespace Cert
def pick (L : List (List Int)) (i j : Nat) := L[i]![j]!
def tail (x : Nat) (L : List Int) := if x=0 then (0:Int) else L[x-1]!
def path (a : Vert) (i : Face) := if a.val=0 then (0:Int) else pick tree (a.val-1) i.val
def back (i : Face) (a : Hor) := tail a.val dual[i.val]!
def dx (i : Face) (a : Vert) := tail a.val joinX[i.val]!
def dy (i : Face) (a : Hor) := tail a.val joinY[i.val]!
def dz (i : Face) := pick joinZ 0 i.val

def cmp (i j : Face) :=
  timesZ vx (fun a => X a i) (fun a => path a j)+timesZ vy (back i) (fun a => Y a j)
def combo (i j : Face) :=
  timesZ vx (dx i) (fun a => X a j)+timesZ vy (dy i) (fun a => Y a j)+
    (if j=0 then dz i else 0)
def twice (i j : Face) := if i=j then (1:Int) else 0

theorem bothI {α β : Type} {U : List α} {V : List β}
    (a : ∀ i,i∈U) (b : ∀ j,j∈V) (f g : α → β → Int)
    (h : (U.all fun i => V.all fun j => f i j==g i j)=true) :
    ∀ i j, f i j=g i j := fun i j =>
  eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp h i (a i)) j (b j))

theorem vxAll (a : Vert) : a∈vx := List.mem_finRange _
theorem vyAll (a : Hor) : a∈vy := List.mem_finRange _
end Cert
end Frame09
