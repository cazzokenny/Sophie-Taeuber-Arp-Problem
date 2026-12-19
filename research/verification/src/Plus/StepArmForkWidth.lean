import Plus.StepArmSlant
open Poly Peel Junction
open Few (SepX SepY SepZ Part Central)
namespace Arm05
set_option maxHeartbeats 2200000
variable {p q r : Box} {s w h : Int} {k : Nat}


variable {a b : Int} {i j : Nat}

def Width (s : Int) (k : Nat) (w : Int) :=
  (∃ m : Nat,3*m<k ∧ (w=s ∨ (k:Int)*w=3*m*s)) ∨ (k=17 ∧ 5*w=4*s)

theorem narrowRoot {x : Rat} (lo : 0<x) (hi : x<4)
    (u : 17*x^2*(4-x)=150*(4*(j:Rat)-((i:Rat)+j)*x)) : False := by
  obtain ⟨n,y,z,e⟩ := Trap.denominator (k:=17) (m:=4) (i:=-150*((i:Int)+j)) (j:=600*(j:Int))
    lo (by norm_cast) (primeFree Net45.p17) (by
      simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_neg,Rat.intCast_ofNat,
        Rat.intCast_natCast,Rat.natCast_ofNat];grind)
  have h : 17*(n:Int)^2*(4-n)=150*(4*(j:Int)-((i:Int)+j)*n) := by
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_pow,Rat.intCast_mul,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_ofNat,
      Rat.intCast_natCast,←e,u]
  rcases (show n=1 ∨ n=2 ∨ n=3 by omega) with rfl|rfl|rfl <;> norm_cast at h <;> omega

theorem narrowSide {W x y : Rat} (H : 5*W=4) (l : 0<x) (v : x<W)
    (c : 17*(W-x)*y=3*(i:Rat)) (d : 17*x*(x+2*y)=6*(j:Rat)) : False := by
  apply narrowRoot (i:=i) (j:=j) (x:=5*x) (by grind) (by grind)
  have C := congrArg (fun u : Rat => u*x) c
  have D := congrArg (fun u : Rat => u*(W-x)) d
  dsimp only at C D;grind

theorem Width.prohibit (hp : IsPrime k) (l : 11≤k) (z : 0<s) (D : Width s k w)
    (r : 0<a) (t : a<w) (E : (k:Int)*((w-a)*b)=3*i*s^2)
    (F : (k:Int)*(a*(a+2*b))=6*j*s^2) : False := by
  let W := (w:Rat)/s
  let x := (a:Rat)/s
  let y := (b:Rat)/s
  have sp := castPos z
  have A : W*s=w := Rat.div_mul_cancel (by grind)
  have B : x*s=a := Rat.div_mul_cancel (by grind)
  have C : y*s=b := Rat.div_mul_cancel (by grind)
  have f := congrArg (fun v : Int => (v:Rat)) E
  have g := congrArg (fun v : Int => (v:Rat)) F
  simp only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_add,Rat.intCast_pow,Rat.intCast_ofNat,
    Rat.intCast_natCast,←A,←B,←C] at f g
  have U : (k:Rat)*(W-x)*y=3*(i:Rat) := canc (Rat.mul_pos sp sp) (by grind)
  have V : (k:Rat)*x*(x+2*y)=6*(j:Rat) := canc (Rat.mul_pos sp sp) (by grind)
  have lo : 0<x := small sp (by have := castPos r;grind)
  have hi : x<W := small sp (by have := Rat.intCast_lt_intCast.mpr t;grind)
  rcases D with ⟨m,u,rfl|c⟩|⟨rfl,c⟩
  · exact Trap.boxY hp l u (.inl (canc sp (by grind))) lo hi U V
  · have h := congrArg (fun v : Int => (v:Rat)) c
    simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,←A] at h
    exact Trap.boxY hp l u (.inr (canc sp (by grind))) lo hi U V
  have h := congrArg (fun v : Int => (v:Rat)) c
  simp only [Rat.intCast_mul,Rat.intCast_ofNat,←A] at h
  exact narrowSide (canc sp (by grind)) lo hi (by simpa using U) (by simpa using V)

end Arm05
