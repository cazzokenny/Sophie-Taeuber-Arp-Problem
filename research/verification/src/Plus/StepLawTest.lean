import Plus.StepLawLift
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 1300000
variable {x d a : Int}

def at2 (d a : Int) : Bool :=
  (a%32==0) ||
  if d%2=1 then a%8==d%8 || a%32==4*d%32 || a%128==16*d%128
  else a%16==d%16 || a%64==4*d%64

def at3 (d a : Int) : Bool :=
  (a%9==0) || if d%3=0 then a%9==d%9 else a%3==d%3

theorem oddKey (h : d%2=1) (t : (128:Int)∣a-d*x^2) : at2 d a=true := by
  simp only [at2,if_pos h,Bool.or_eq_true,beq_iff_eq]
  have e (y : Int) (n : y%2=1) : 8∣d*y^2-d := by
    have := Zig.sq8 y
    exact Zig.viaD (Int.dvd_mul_of_dvd_right (b:=d) (show 8∣y^2-1 by omega)) (by grind)
  by_cases u : x%2=1
  · have := e _ u;omega
  obtain ⟨y,rfl⟩ := (show 2∣x by omega)
  rw [show d*(2*y)^2=4*(d*y^2) by grind] at t
  by_cases v : y%2=1
  · have := e _ v;omega
  obtain ⟨z,rfl⟩ := (show 2∣y by omega)
  rw [show d*(2*z)^2=4*(d*z^2) by grind] at t
  by_cases w : z%2=1
  · have := e _ w;omega
  obtain ⟨c,rfl⟩ := (show 2∣z by omega)
  rw [show d*(2*c)^2=4*(d*c^2) by grind] at t
  omega

theorem evenKey (h : d%2≠1) (t : (128:Int)∣a-d*x^2) : at2 d a=true := by
  simp only [at2,if_neg h,Bool.or_eq_true,beq_iff_eq]
  obtain ⟨u,rfl⟩ := (show 2∣d by omega)
  have e (y : Int) (n : y%2=1) : 16∣2*u*y^2-2*u := by
    have := Zig.sq8 y
    obtain ⟨b,k⟩ := (show 8∣y^2-1 by omega)
    exact ⟨u*b,by grind⟩
  by_cases r : x%2=1
  · have := e _ r;omega
  obtain ⟨y,rfl⟩ := (show 2∣x by omega)
  rw [show 2*u*(2*y)^2=4*(2*u*y^2) by grind] at t
  by_cases v : y%2=1
  · have := e _ v;omega
  obtain ⟨z,rfl⟩ := (show 2∣y by omega)
  rw [show 2*u*(2*z)^2=8*(u*z^2) by grind] at t
  omega

theorem pass2 (t : (128:Int)∣a-d*x^2) : at2 d a=true :=
  if h : d%2=1 then oddKey h t else evenKey h t

theorem pass3 (t : (9:Int)∣a-d*x^2) : at3 d a=true := by
  by_cases e : 3∣x
  · obtain ⟨u,rfl⟩ := e
    rw [show d*(3*u)^2=9*(d*u^2) by grind] at t
    simp only [at3,Bool.or_eq_true,beq_iff_eq]
    exact .inl (by omega)
  have a : 3∣x^2-1 := by
    rw [Int.dvd_iff_emod_eq_zero,show x^2=x*x by grind,Int.sub_emod,Int.mul_emod]
    rcases (show x%3=1 ∨ x%3=2 by omega) with u|u <;> rw [u] <;> decide
  obtain ⟨v,w⟩ := a
  unfold at3
  split
  next k =>
    obtain ⟨m,rfl⟩ := (show 3∣d by omega)
    have : 9∣3*m*x^2-3*m := ⟨m*v,by grind⟩
    simp only [Bool.or_eq_true,beq_iff_eq];omega
  have : 3∣d*x^2-d := ⟨d*v,by grind⟩
  simp only [Bool.or_eq_true,beq_iff_eq];omega
end Local05
