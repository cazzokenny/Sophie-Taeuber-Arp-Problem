import Plus.RaySeparator
import Plus.NetGrid
import Plus.TrapY
import Plus.TrapRational
import Plus.BoxY
open Poly Peel Junction
open Few (SepX SepY SepZ Part Central)
namespace Arm05
set_option maxHeartbeats 2200000
variable {p q r : Box} {s w h : Int} {k : Nat}


def check (t a l : Nat) :=
  (List.range a).all fun x => decide (0<x →
    (t:Int)*x^2*((a:Int)-x)≠(l:Int)*((a:Int)-2*x))

/-- A scale for which a diagonal corner of unit weight cannot be a
trapezoid, and the remaining three-region junction has no rational root. -/
def Safe (s : Int) (k : Nat) (w : Int) :=
  6*s^2≤(k:Int)*w^2 ∧ ∃ a b t l : Nat,0<b ∧ b*w=a*s ∧
    (t=1 ∨ t=k) ∧ k*l=6*t*b^2 ∧ check t a l=true

theorem reject {a t l : Nat} {x : Rat} (z : Free t) (ok : check t a l=true)
    (lo : 0<x) (hi : x<a) (e : (t:Rat)*x^2*((a:Rat)-x)=(l:Rat)*((a:Rat)-2*x)) : False := by
  obtain ⟨i,g,h,j⟩ := Trap.denominator (k:=t) (i:=-2*(l:Int)) (j:=(l:Int)*a)
    lo hi z (by
      simp only [Rat.intCast_mul,Rat.intCast_neg,Rat.intCast_natCast,
        Rat.intCast_ofNat];grind)
  have v := of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_range.mpr h))
  apply v g
  apply Rat.intCast_inj.mp
  simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_sub,Rat.intCast_natCast,
    Rat.intCast_ofNat,←j,e]

theorem Safe.noFork {u v : Int} (d : Safe s k w) (hp : IsPrime k)
    (sp : 0<s) (lo : 0<u) (hi : u<w) (E : (k:Int)*((w-u)*v)=3*s^2)
    (F : (k:Int)*(u*(u+2*v))=6*s^2) : False := by
  obtain ⟨_,a,b,t,l,bp,H,root,L,R⟩ := d
  have fr : Free t := by
    rcases root with rfl|rfl
    · intro n j
      have y := Nat.le_of_dvd (by decide : 0<1) j
      have z := Nat.mul_le_mul (show 1≤n ∨ n=0 by omega |>.resolve_right (by
        intro e;subst n;simp at j)) (Nat.le_refl n)
      rw [Nat.pow_two] at y;omega
    exact primeFree hp
  have G : (k:Int)*u^2*(w-u)=6*s^2*(w-2*u) := by
    have g := congrArg (fun x : Int => x*u) E
    have f := congrArg (fun x : Int => x*(w-u)) F
    dsimp only at g f;grind
  have I : (k:Int)*l=6*(t:Int)*b^2 := by exact_mod_cast L
  have bp' : (0:Int)<b := by omega
  have J : (t:Int)*(b*u)^2*((a:Int)*s-b*u)=(l:Int)*s^2*((a:Int)*s-2*(b*u)) := by
    rw [←H]
    have U := congrArg (fun n : Int => n*(t:Int)*b^3) G
    have V := congrArg (fun n : Int => n*b*s^2*(w-2*u)) I
    dsimp only at U V
    apply Int.eq_of_mul_eq_mul_left (show (k:Int)≠0 by have := hp.1;omega)
    grind
  let x := ((b*u:Int):Rat)/s
  have pos := castPos sp
  have B : x*s=((b*u:Int):Rat) := Rat.div_mul_cancel (by grind)
  apply reject (x:=x) fr R
  · exact small pos (by have := castPos (Int.mul_pos bp' lo);grind)
  · have z := Rat.intCast_lt_intCast.mpr (Int.mul_lt_mul_of_pos_left hi bp')
    rw [H,←B] at z
    simp only [Rat.intCast_mul,Rat.intCast_natCast] at z
    exact small pos z
  have f := congrArg (fun n : Int => (n:Rat)) J
  dsimp only at f
  simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_pow,Rat.intCast_sub,Rat.intCast_ofNat] at f B
  rw [←B] at f
  apply canc (Rat.mul_pos pos (Rat.mul_pos pos pos));grind
end Arm05
