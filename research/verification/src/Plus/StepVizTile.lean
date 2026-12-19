import Plus.StepVizUnits
import Poly.Supports
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

open Poly
def side : Int := 4435200
def wide (i : Face) : Int := if i=0 then side else Frame.oct Frame.coords[i.val-1]!
def high (i : Face) : Int := if i=0 then -side else Frame.height Frame.coords[i.val-1]!

def template (x y : Rat) : Board Rat
  | (i,false) => (wide i:Rat)*(x/side)
  | (i,true) => (high i:Rat)*(y/side)

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem dimensions : faces.all (fun i => decide (i≠0 → 0<wide i ∧ 0<high i ∧
    24*wide i*high i=side*side))=true := by decide +kernel

theorem geometry (i : Face) (e : i≠0) :
    0<wide i ∧ 0<high i ∧ 24*wide i*high i=side*side :=
  of_decide_eq_true (List.all_eq_true.mp dimensions i (allFaces i)) e

theorem cycles : (vy.all fun a => timesZ faces (Y a) wide==0)=true ∧
    (vx.all fun a => timesZ faces (X a) high==0)=true := by decide +kernel

theorem rescale {u v : Face → Int} (h : timesZ faces u v=0) (z : Rat) :
    dot u (fun i => (v i:Rat)*z)=0 := by
  calc
    _ = z*dot u (fun i => (v i:Rat)) := by
      unfold dot;rw [←mulSum];apply sumEq;intro i _;grind
    _ = _ := by rw [dotCast,h];simp

theorem genuine (x y : Rat) : Killed (D Rat) (template x y) := by
  apply (killedIff _).mpr
  constructor
  · exact fun a => rescale (u:=Y a) (v:=wide)
      (eq_of_beq (List.all_eq_true.mp cycles.1 a (Cert.vyAll a))) (x/side)
  exact fun a => rescale (u:=X a) (v:=high)
    (eq_of_beq (List.all_eq_true.mp cycles.2 a (Cert.vxAll a))) (y/side)

theorem sidePos : 0<(side:Rat) := by decide +kernel

theorem positive {x y : Rat} (a : 0<x) (b : 0<y) : Interior (template x y) := by
  intro i k
  obtain ⟨u,v,_⟩ := geometry i k
  have p : 0<(wide i:Rat) := by simpa using Rat.intCast_lt_intCast.mpr u
  have t : 0<(high i:Rat) := by simpa using Rat.intCast_lt_intCast.mpr v
  have l := Rat.inv_pos.mpr sidePos
  simp only [template,Rat.div_def]
  exact ⟨Rat.mul_pos p (Rat.mul_pos a l),Rat.mul_pos t (Rat.mul_pos b l)⟩

theorem equalArea {x y A : Rat} (t : x*y=24*A) (i : Face) (k : i≠0) :
    template x y (i,false)*template x y (i,true)=A := by
  obtain ⟨_,_,h⟩ := geometry i k
  have r := congrArg (fun n : Int => (n:Rat)) h
  simp only [Rat.intCast_mul,Rat.intCast_ofNat] at r
  have n := sidePos
  have p := Rat.div_mul_cancel (a:=x) (by grind : (side:Rat)≠0)
  have q := Rat.div_mul_cancel (a:=y) (by grind : (side:Rat)≠0)
  have e := Rat.mul_pos n n
  apply fieldCancel (a:=(side:Rat)*side) (by grind)
  simp only [template]
  calc
    _ = (wide i:Rat)*high i*(x/side*side)*(y/side*side) := by grind
    _ = _ := by rw [p,q,←r];grind

theorem outside (x y : Rat) :
    template x y (0,false)=x ∧ template x y (0,true)= -y := by
  have h := sidePos
  have p := Rat.div_mul_cancel (a:=x) (by grind : (side:Rat)≠0)
  have q := Rat.div_mul_cancel (a:=y) (by grind : (side:Rat)≠0)
  change (side:Rat)*(x/side)=x ∧ ((-side:Int):Rat)*(y/side)= -y
  grind
end Frame09
