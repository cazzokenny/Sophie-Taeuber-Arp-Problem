import Plus.StepLawReduced
open Poly Gaps05
namespace Curve05
set_option maxHeartbeats 1800000
variable {p t s : Nat} {i j x y z a b c : Int}

/-- Pointwise version of the half-sum construction. Retain the
equations relating all output coordinates to the given input. -/
theorem decompose (h : Parameters p i j) (r : Reduced (2*s) x)
    (e : Equations p i j (2*s) x y z) (u : (p:Int)∣y-x) (v : (p:Int)∣z-x) :
    ∃ a b c, x=a+b-c ∧ y=a+c-b ∧ z=b+c-a ∧ Normal p i j s a b c := by
  have hp := h.prime
  have lp := h.large
  have il := h.il;have ir := h.ir;have jl := h.jl;have jr := h.jr
  have pr : IsPrime 2 := by refine ⟨by decide,?_⟩;intro d l m;omega
  obtain ⟨xo,yo,zo⟩ := r.units e pr (by omega)
  obtain ⟨x3,y3,z3⟩ := Reduced.atThree hp lp r e il ir
  obtain ⟨xp,yp,zp⟩ := Reduced.atPrime hp lp r e il ir
  obtain ⟨a,ha⟩ := (show (2:Int)∣x+y by omega)
  obtain ⟨b,hb⟩ := (show (2:Int)∣x+z by omega)
  obtain ⟨c,hc⟩ := (show (2:Int)∣y+z by omega)
  have w : (p:Int)∣z-y := Zig.viaD (Int.dvd_sub v u) (by grind)
  obtain ⟨_,pa⟩ := unitSum lp hp xp u ha.symm
  obtain ⟨_,pb⟩ := unitSum lp hp xp v hb.symm
  obtain ⟨_,pc⟩ := unitSum lp hp yp w hc.symm
  have div (m n α β : Int) (g : 2*(n-m)=β-α) (d : (p:Int)∣β-α) : (p:Int)∣n-m := by
    apply Zig.remove hp (a:=2) (fun k => by have := Int.le_of_dvd (by decide : (0:Int)<2) k;omega)
    exact Zig.viaD d g.symm
  have da : (p:Int)∣c-b := div b c x y (by omega) u
  have db : (p:Int)∣c-a := div a c x z (by omega) v
  have dc : (p:Int)∣b-a := div a b y z (by omega) w
  have gl := e.one;have gr := e.two
  simp only [Int.natCast_mul] at gl gr
  have ea : a*(c-b)=6*i*p*(s:Int)^2 := by
    rw [show x=a+b-c by omega,show y=a+c-b by omega] at gl
    grind
  have ec : c*(b-a)=6*j*p*(s:Int)^2 := by
    rw [show y=a+c-b by omega,show z=b+c-a by omega] at gr
    grind
  have eb : b*(c-a)=6*(i+j)*p*(s:Int)^2 := by grind
  have st : 0<(s:Int) := by have := r.1;omega
  have prim (q : Nat) (j : IsPrime q) (d : (q:Int)∣s) :=
    r.units e j (Nat.dvd_mul_left_of_dvd (Int.natCast_dvd_natCast.mp d) 2)
  refine ⟨a,b,c,by omega,by omega,by omega,ea,ec,by omega,by omega,by omega,by omega,
    factor lp il (by omega) pa da ?_ st ea,factor lp (by omega) (by omega) pb db ?_ st eb,
    factor lp jl (by omega) pc dc ?_ st ec⟩
  · exact coprimePair hp ea il (by omega) xo x3 (by omega) pa (fun q h d => (prim q h d).1)
  · exact coprimePair hp eb (by omega) (by omega) xo x3 (by omega) pb (fun q h d => (prim q h d).1)
  exact coprimePair hp ec jl (by omega) yo y3 (by omega) pc (fun q h d => (prim q h d).2.1)
end Curve05
