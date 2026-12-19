import Plus.StepTriple
open Poly Peel
namespace Guill05
set_option maxHeartbeats 1600000
variable {p : Nat} {x y z : Rat}

def Congruent (n : Nat) := ∃ a b c : Rat, 0<a ∧ 0<b ∧ 0<c ∧
    a^2+b^2=c^2 ∧ a*b=2*(n:Rat)

theorem scaled (lp : 11≤p) (e : Triple (6*p) x y z) (l : (z-x)^2<6*p) :
    Recipe p 1 1 (x/p) (y/p) (z/p) := by
  have t := Rat.natCast_pos.mpr (show 0<p by omega)
  have d : (0:Rat)<6*p := by grind
  obtain ⟨u,v⟩ := e.order d
  have r := e.nonuniform d
  have q (w : Rat) := Rat.div_mul_cancel (a:=w) (show (p:Rat)≠0 by grind)
  have a := q x;have b := q y;have c := q z
  have s := e.first;have k := e.second
  refine ⟨Peel.small t (by have := e.fx;grind),Peel.small t (by grind),Peel.small t (by grind),
    canc t ?_,canc t ?_,Peel.small t ?_,?_⟩
  · rw [show p*((y/p)^2-(x/p)^2)*p=(y/p*p)^2-(x/p*p)^2 by grind,b,a,s]
    simp
  · rw [show p*((z/p)^2-(y/p)^2)*p=(z/p*p)^2-(y/p*p)^2 by grind,c,b,k]
    simp
  · rw [show p*(z/p-x/p)^2*p=(z/p*p-x/p*p)^2 by grind,a,c];exact l
  intro m
  apply r
  rw [←a,←b,←c];grind

theorem fromTriple (lp : 11≤p) (e : Triple (6*p) x y z) : Has p 3 := by
  have t := Rat.natCast_pos.mpr (show 0<p by omega)
  obtain ⟨_,_,_,g,l⟩ := e.prepare (by grind)
  exact construct lp (by decide) (by decide) (by decide) (by decide) (scaled lp g l)

theorem toTriangle (lp : 11≤p) (e : Gaps05.Gaps p 1 1) : Congruent (6*p) := by
  obtain ⟨x,y,z,a,b,c,u,v⟩ := e
  simp only [Rat.intCast_one,Rat.mul_one] at u v
  have t := Rat.natCast_pos.mpr (show 0<p by omega)
  have g := (show Triple (6*p) x y z from ⟨a,b,c,u,v⟩).order (by grind)
  exact ⟨z-x,z+x,2*y,by grind,by grind,by grind,by grind,
    by rw [Rat.natCast_mul,Rat.natCast_ofNat];grind⟩

theorem unequal (hp : IsPrime p) (lp : 11≤p) (a : 0<x)
    (m : x^2=12*p) : False := by
  have n := Rat.natCast_pos.mpr (show 0<p by omega)
  apply Trap.noTriangle hp lp
  have k := Rat.div_mul_cancel (a:=x) (show (p:Rat)≠0 by grind)
  refine ⟨2,x/p,by omega,by omega,Peel.small n (by grind),canc n ?_⟩
  rw [show p*(x/p)^2*p=(x/p*p)^2 by grind,k,m,Rat.natCast_ofNat];grind

theorem fromTriangle (hp : IsPrime p) (lp : 11≤p) (g : Congruent (6*p)) :
    Has p 3 := by
  obtain ⟨a,b,c,qa,qb,qc,e,f⟩ := g
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at f
  have r : a≠b := by intro k;subst b;exact unequal hp lp qa (by grind)
  have d (w : Rat) := Rat.div_mul_cancel (a:=w) (by decide : (2:Rat)≠0)
  have m := d c;have n := d (a+b)
  have l := d (a-b);have h := d (b-a)
  by_cases k : a<b
  · exact fromTriple lp (show Triple _ ((b-a)/2) (c/2) ((a+b)/2) from
      ⟨by grind,by grind,by grind,by grind,by grind⟩)
  exact fromTriple lp (show Triple _ ((a-b)/2) (c/2) ((a+b)/2) from
    ⟨by grind,by grind,by grind,by grind,by grind⟩)

theorem iffThree (hp : IsPrime p) (lp : 11≤p) :
    Minimum (Has p) 3 ↔ Congruent (6*p) :=
  ⟨fun m => toTriangle lp (threeGaps hp lp m.1),
    fun g => ⟨fromTriangle hp lp g,fun _ => lower hp lp⟩⟩
#print axioms iffThree
end Guill05
