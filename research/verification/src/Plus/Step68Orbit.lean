import Plus.Step68Trace
open Poly
namespace Trace68
set_option maxHeartbeats 1600000
variable {p D j L A u v : Nat} {a : Int} {r s : Rat} {x y : Nat → Rat}

structure Orbit (A : Nat) (r s : Rat) (x y : Nat → Rat) : Prop where
  unit : r^2+A*s^2=1
  origin : x 0^2+A*(y 0)^2=1
  re : ∀ n, x (n+1)=r*x n-A*s*y n
  im : ∀ n, y (n+1)=s*x n+r*y n
def dot (A : Nat) (x y : Nat → Rat) (n : Nat) := x n*x 0+A*y n*y 0

theorem rel (o : Orbit A r s x y) (n : Nat) :
    dot A x y (n+2)=2*r*dot A x y (n+1)-dot A x y n := by
  have h := o.unit
  have f : x (n+2)=2*r*x (n+1)-x n := by
    have t := congrArg (fun u => u*x n) h
    rw [o.re (n+1),o.re n,o.im n]
    dsimp only at t;grind
  have g : y (n+2)=2*r*y (n+1)-y n := by
    have t := congrArg (fun u => u*y n) h
    rw [o.im (n+1),o.re n,o.im n]
    dsimp only at t;grind
  unfold dot;rw [f,g];grind

theorem start (o : Orbit A r s x y) :
    dot A x y 0=1 ∧ dot A x y 1=r := by
  have h := o.origin
  unfold dot;constructor
  · grind
  have t := congrArg (fun u => u*r) h
  dsimp only at t
  rw [o.re 0,o.im 0];grind

theorem traceAt (o : Orbit A r s x y) (e : 2*D*r=a) (n : Nat) :
    (trace a D n:Rat)=2*(D:Rat)^n*dot A x y n := by
  induction n using Nat.strongRecOn with
  | ind n hyp =>
    match n with
    | 0 => rw [trace,(start o).1];grind
    | 1 => rw [trace,(start o).2];grind
    | n+2 =>
    have ih := hyp n (by omega)
    have jh := hyp (n+1) (by omega)
    rw [trace,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_natCast,
        ih,jh,←e,rel o n]
    simp only [Rat.pow_succ];grind

def slot (A u : Nat) (x y : Rat) :=
  x*(↑(A+u^2:Nat))=(A:Rat)-u^2 ∧ y*(↑(A+u^2:Nat))=2*u
def numerator (A u v : Nat) : Int :=
  2*(((A:Int)-u^2)*((A:Int)-v^2)+4*A*u*v)
theorem dotInt (f : slot A u (x 0) (y 0)) (g : slot A v (x j) (y j)) :
    2*dot A x y j*(↑(A+u^2:Nat))*(↑(A+v^2:Nat))=(numerator A u v:Rat) := by
  let b := (↑(A+u^2:Nat):Rat)
  let c := (↑(A+v^2:Nat):Rat)
  have h : 2*dot A x y j*b*c=2*((x 0*b)*(x j*c)+A*(y 0*b)*(y j*c)) := by
    unfold dot;grind
  change 2*dot A x y j*b*c=_
  rw [h]
  unfold b c
  rw [f.1,f.2,g.1,g.2]
  unfold numerator
  simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_pow,
    Rat.intCast_ofNat,Rat.intCast_natCast];grind

theorem denominatorPower (o : Orbit A r s x y) (e : 2*D*r=a) (c : D.Coprime a.natAbs)
    (f : slot A u (x 0) (y 0)) (g : slot A v (x j) (y j)) :
    D^j ∣ (A+u^2)*(A+v^2) := by
  by_cases h : j=0
  · subst j;simp
  have t : (↑(D^j:Nat):Int) ∣ trace a D j*↑((A+u^2)*(A+v^2):Nat) := by
    refine ⟨numerator A u v,?_⟩
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_natCast,
      Rat.natCast_mul,Rat.natCast_pow,traceAt o e,←dotInt f g]
    grind
  have z := Int.natAbs_dvd_natAbs.mpr t
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at z
  exact (coprime c (by omega)).dvd_of_dvd_mul_left z

theorem distance (o : Orbit A r s x y) (e : 2*D*r=a) (c : D.Coprime a.natAbs)
    (f : slot A u (x 0) (y 0)) (g : slot A v (x j) (y j))
    (b : 0<A) (k : A≤3*L^2) (h : u^2≤2*L^2) (w : v^2≤2*L^2) :
    D^j≤25*L^4 := by
  have t := Nat.le_of_dvd (Nat.mul_pos (show 0<A+u^2 by omega) (show 0<A+v^2 by omega))
    (denominatorPower o e c f g)
  have i := Nat.mul_le_mul (show A+u^2≤5*L^2 by omega) (show A+v^2≤5*L^2 by omega)
  rw [show 5*L^2*(5*L^2)=25*L^4 by grind] at i
  exact Nat.le_trans t i
end Trace68
