import Plus.RectPairs
import Plus.Sector
open Poly Contact Peel
namespace Rect.Census
set_option maxHeartbeats 9000000
set_option maxRecDepth 8500
abbrev P0 : Nat := 119989756886297
structure Input where
  k : Nat
  firstX : Bool
  z : Rat
def data : List Input :=
  [⟨254744,false,1229/2⟩,⟨289779,true,8181⟩,⟨716677,false,2532⟩,
   ⟨833152,true,31632⟩,⟨1198076,true,12864⟩,⟨1575863,false,25266⟩,
   ⟨1657303,true,1657303/81⟩,⟨1692338,true,31452⟩]
namespace Input
def A : Rat := 3/P0
def S (r : Input) := 12*r.z/P0
def T (r : Input) := A/r.S-r.S/2
def W (r : Input) := r.S+A/r.T
def H (r : Input) := 3*A/r.W
def U0 : Rat := F.1/(F.2:Rat)
def V0 : Rat := G.1/(G.2:Rat)
def u (r : Input) := if r.firstX then U0 else V0
def v (r : Input) := if r.firstX then V0 else U0
def X (r : Input) := r.W/r.u
def Y (r : Input) := r.H/r.v
def s (r : Input) := r.S/r.X
def t (r : Input) := r.T/r.Y
def check (r : Input) : Bool := decide (
  0<r.S ∧ r.S<r.W ∧ r.W<r.X ∧ 0<r.T ∧ r.T+r.S<r.H ∧ r.H<r.Y ∧
  r.X*r.Y=139*A ∧ r.S*(r.T+r.S/2)=A ∧ (r.W-r.S)*r.T=A ∧ r.W*r.H=3*A ∧
  r.u*r.X=r.W ∧ r.v*r.Y=r.H ∧
  (0<r.s ∧ r.s<r.u ∧ r.u<1) ∧ (0<r.t ∧ r.t<r.v ∧ r.v<1) ∧
  139*r.u*r.v=3 ∧ 139*(r.u-r.s)*r.t=1 ∧
  P0.Coprime r.v.den ∧ P0∣r.t.den)
end Input
open Input
theorem parameters : data.map Input.k=Thin.eight ∧ data.all Input.check=true ∧
    U0*F.2=1*F.1 ∧ V0*G.2=1*G.1 := by decide +kernel

theorem integralDen (x : Rat) (a : O P0 x) : ¬P0∣x.den := by
  intro h
  obtain ⟨b,_,cp,j,e⟩ := a
  have d : (b:Int)*x.num=j*(x.den:Int) := by
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_natCast,←O.reduced,←e];grind
  have m : b*x.num.natAbs=j.natAbs*x.den := by
    have := congrArg Int.natAbs d
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using this
  have k : P0∣b*x.num.natAbs := m.symm ▸ Nat.dvd_mul_left_of_dvd h _
  have t := Nat.dvd_gcd (cp.dvd_of_dvd_mul_left k) h
  rw [x.reduced] at t
  exact (by decide : ¬ P0∣1) t
#print axioms parameters
end Rect.Census
