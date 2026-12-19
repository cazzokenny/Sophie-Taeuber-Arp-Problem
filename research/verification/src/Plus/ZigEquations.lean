import Plus.ZigClear
open Poly Peel
namespace Zig
set_option maxHeartbeats 1600000
/-- The doubled areas on the left and right of segment i, in units of 1/p. -/
def Step (p : Nat) (x b c V : Rat) (i j : Nat) :=
  (p:Rat)*(2*x*V+x^2-c^2)=6*i ∧
  (p:Rat)*(2*(1-x)*V+(1-x)^2-(1-b)^2)=6*j

variable {p i j : Nat} {a b c s : Int} {x y z V : Rat}
theorem Step.scaled (f : Step p x y z V i j)
    (ha : sc s x a) (hb : sc s y b) (hc : sc s z c) :
    (p:Int)*((s-a)*(a^2-c^2)-a*((s-a)^2-(s-b)^2))=
      6*s^2*(i*(s-a)-j*a) := by
  have l := congrArg (fun u : Rat => u*(1-x)*s^3) f.1
  have r := congrArg (fun u : Rat => u*x*s^3) f.2
  dsimp only at l r
  apply Rat.intCast_inj.mp
  unfold sc at ha hb hc
  simp only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_pow,Rat.intCast_ofNat,Rat.intCast_natCast,ha,hb,hc]
  grind

theorem stripMod (hp : IsPrime p) {T U : Int} (h : (p:Int)*T=s^2*U) : s∣T := by
  by_cases q : (p:Int)∣s
  · obtain ⟨k,rfl⟩ := q
    exact ⟨k*U,Int.eq_of_mul_eq_mul_left (show (p:Int)≠0 by have := hp.1;omega) (by grind)⟩
  have v := remove hp q (b:=s*U) (by exact ⟨T,by grind⟩)
  obtain ⟨w,d⟩ := remove hp q v
  exact ⟨s*w,Int.eq_of_mul_eq_mul_left (show (p:Int)≠0 by have := hp.1;omega) (by rw [d] at h;grind)⟩

theorem Step.modular (hp : IsPrime p) (f : Step p x y z V i j)
    (ha : sc s x a) (hb : sc s y b) (hc : sc s z c) :
    s∣a*(b^2+c^2-2*a^2) := by
  have u := f.scaled ha hb hc
  rw [show (6:Int)*s^2*(i*(s-a)-j*a)=s^2*(6*(i*(s-a)-j*a)) by grind] at u
  obtain ⟨t,e⟩ := stripMod hp u
  exact ⟨t-(3*a^2-c^2-2*a*b),by grind⟩

theorem Step.endpoint (f : Step p x x z V i j) (ha : sc s x a) (hc : sc s z c) :
    (p:Int)*(a^2-c^2)*(s-a)=6*s^2*((i+j)*(s-a)-j*s) ∧
    (p:Rat)*V*((s:Rat)-a)=3*j*s := by
  have h := f.scaled ha ha hc
  have v := congrArg (fun t : Rat => t*s) f.2;dsimp only at v
  exact ⟨by grind,by rw [ha];grind⟩
end Zig
