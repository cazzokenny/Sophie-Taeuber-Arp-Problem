import Plus.CrownExchange
open Std Lean.Grind
open Exchange37
namespace Boundary36
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
open Narrow
variable {p : Nat} {S a b c u v : Int}

theorem pole_int (h : Poly.IsPrime p) (l : 11≤p) (n : ¬(p:Int)∣S)
    (r : u.natAbs.Coprime v.natAbs)
    (e : 6*S*v^2=(p:Int)*(a*u^2+2*b*u*v+c*v^2)) : (p:Int)∣a := by
  have h6 : ¬(p:Int)∣6 := interval (by decide) (by omega)
  have d : (p:Int)∣v^2 := Zig.remove h (prod h h6 n) ⟨_,e⟩
  have t : (p:Int)∣v := Classical.byContradiction fun f => Zig.noSq h f d
  have k : ¬(p:Int)∣u := by
    intro g
    have j := Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr g) (Int.natAbs_dvd_natAbs.mpr t)
    rw [r.gcd_eq_one,Int.natAbs_natCast] at j
    have := Nat.le_of_dvd (by decide : 0<1) j
    omega
  obtain ⟨z,rfl⟩ := t
  apply Zig.remove h (Zig.noSq h k)
  refine ⟨6*S*z^2-2*b*u*z-c*p*z^2,?_⟩
  apply Int.eq_of_mul_eq_mul_left (show (p:Int)≠0 by omega)
  grind

theorem pole (h : Poly.IsPrime p) (l : 11≤p) (n : ¬(p:Int)∣S)
    (t : Rat) (e : 6*(S:Rat)=p*((a:Rat)*t^2+2*b*t+c)) : (p:Int)∣a := by
  have g := t.num_divInt_den
  rw [Rat.divInt_eq_div,Rat.intCast_natCast] at g
  have z : t*t.den=t.num := (congrArg (fun x : Rat => x*t.den) g).symm.trans
    (Rat.div_mul_cancel (by have := Rat.natCast_pos.mpr t.den_pos;grind))
  apply pole_int (u:=t.num) (v:=t.den) (b:=b) (c:=c) h l n
  · rw [Int.natAbs_natCast];exact t.reduced
  apply Rat.intCast_inj.mp
  simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_add,Rat.intCast_ofNat,
    Rat.intCast_natCast,←z]
  rw [e];grind

def multiple (p : Nat) (x : Rat) := ∃a : Int, x=a ∧ (p:Int)∣a

theorem short_zero {x : Rat} {D : Int} (e : multiple p x) (a : Cap (2*D) x)
    (l : 2*D<(p:Int)) : x=0 := by
  obtain ⟨j,rfl,m⟩ := e
  have u : -(2*D)≤j := Rat.intCast_le_intCast.mp (by
    rw [Rat.intCast_neg,Rat.intCast_mul,Rat.intCast_ofNat];exact a.1)
  have v : j≤2*D := Rat.intCast_le_intCast.mp (by
    rw [Rat.intCast_mul,Rat.intCast_ofNat];exact a.2)
  rw [Int.eq_zero_of_dvd_of_natAbs_lt_natAbs m (by omega)];rfl
end Boundary36
