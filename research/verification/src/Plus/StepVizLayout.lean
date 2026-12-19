import Plus.StepVizAccessible
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

open Poly Exact
def inner := faces.filter (· != 0)

theorem rawList : inner.map (fun i => (wide i,high i))=(board false).map (fun r => (r.u,r.v)) ∧
    inner.length=24 := by decide +kernel

theorem actual (x y : Rat) :
    inner.map (fun i => (template x y (i,false),template x y (i,true)))=
    (board false).map (fun r => (length x r,y*r.v/dimD)) := by
  let f (p : Int × Int) := ((p.1:Rat)*(x/side),(p.2:Rat)*(y/side))
  have h := congrArg (List.map f) rawList.1
  simp only [List.map_map,Function.comp_def] at h
  refine h.trans ?_
  apply List.map_congr_left;intro r _
  dsimp only [f,length]
  change _ = (x*r.u/side,y*r.v/side)
  simp only [Rat.div_def];grind

theorem actualNames (x y : Rat) :
    inner.map (fun i => template x y (i,false))=entries x false := by
  have h := congrArg (List.map Prod.fst) (actual x y)
  simp only [List.map_map,Function.comp_def] at h
  exact h

namespace Lines
open Poly.Frame

def atX (a : Nat) (p : Poly.Frame.Rect) :=
  p.1==a || p.1+oct p==a
def atY (b : Nat) (p : Poly.Frame.Rect) :=
  p.2.1==b || p.2.1+height p==b
def barsX (a b : Nat) :=
  coords.any fun p => atX a p && p.2.1≤b && b<p.2.1+height p
def barsY (b a : Nat) :=
  coords.any fun p => atY b p && p.1≤a && a<p.1+oct p

def consecutive (f : Nat → Bool) (L : List Nat) :=
  let R := L.filter f
  !R.isEmpty && L.all (fun t => (R.any (fun j => decide (j<t)) && R.any (fun j => decide (t<j))) == false || f t)

def endsAt (a b : Nat) (p : Poly.Frame.Rect) := atX a p && atY b p
def sidePass (a b : Nat) (p : Poly.Frame.Rect) :=
  (atX a p && p.2.1<b && b<p.2.1+height p) ||
  (atY b p && p.1<a && a<p.1+oct p)

def junction (a b : Nat) : Bool :=
  let k := (coords.filter (endsAt a b)).length
  let through := (coords.filter (sidePass a b)).length
  let s := (if a=0 ∨ a=Frame.D then 1 else 0) + (if b=0 ∨ b=Frame.D then 1 else 0)
  k==0 || (k==1 && s==2 && through==0) || (k==2 && through+s==1)

def points := xs.flatMap fun a => ys.filterMap fun b =>
  if coords.any (endsAt a b) then some (a,b) else none

set_option maxHeartbeats 32000000
set_option maxRecDepth 16384
theorem connectedX : xs.all (fun a => consecutive (barsX a) ys)=true := by decide +kernel
theorem connectedY : ys.all (fun b => consecutive (barsY b) xs)=true := by decide +kernel
theorem junctions : (xs.all fun a => ys.all (junction a))=true ∧ points.length=50 :=
  by decide +kernel
end Lines
end Frame09
