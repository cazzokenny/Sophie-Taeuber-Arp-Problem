import Plus.LinkMixed
open Poly Peel Contact Fork
namespace Link
set_option maxHeartbeats 2200000
variable {u v w h r : Rat} {p m a b c q : Nat}

theorem centered (M : w*h=3*p*(m:Rat))
    (A : 2*u*h-(h-v)^2=6*p*(a:Rat)) (B : 2*r*h-v^2=6*p*(b:Rat))
    (C : 2*(w-u-r)*v+v^2=6*p*(c:Rat)) :
    (2*v)*(2*h-2*v)*(2*v-h)=12*p*(2*c*h-(m-(a:Rat)-b)*(2*v)) := by
  have f := congrArg (fun x : Rat => x*v) A
  have g := congrArg (fun x : Rat => x*v) B
  have j := congrArg (fun x : Rat => x*v) M
  have k := congrArg (fun x : Rat => x*h) C
  dsimp only at f g j k
  grind

theorem centerIntegral (hq : IsPrime q) (H : O q h)
    (D : v*(2*h-v)*(v-h)=12*p*(2*c*h-(m-(a:Rat)-b)*v)) : O q v := by
  by_cases y : O q v
  · exact y
  have P : O q 12 := ((sixO q).mul (twoO q)).change (by grind)
  have i := inverse hq y
  have e := Rat.mul_inv_cancel v (nz y)
  have B := ((P.mul (integer q p)).mul (((((twoO q).mul (integer q c)).mul H).mul i).sub
    (((integer q m).sub (integer q a)).sub (integer q b))))
  have J : O q ((2*h-v)*(v-h)) := by
    apply B.change
    have g := congrArg (fun x : Rat => x*v⁻¹) D
    dsimp only at g;grind
  have N := O.cancel hq (show ¬O q (2*h-v) from fun z =>
    y ((((twoO q).mul H).sub z).change (by grind))) J
  exact (N.add H).change (by grind)

theorem centerInt {V H : Int} (hp : IsPrime p) (lp : 11≤p) (eq : H=3*m)
    (sm : H<p) (l : 0<V) (g : V<2*H)
    (D : V*(2*H-V)*(V-H)=12*p*(2*c*H-(m-(a:Int)-b)*V)) : V=H := by
  have hv : (3:Int)∣V := cubeND (p:=3) (k:=V)
    (by constructor;decide;intro i l h;rw [show i=2 by omega];decide)
    ⟨m*(3*V^2-2*H*V)-4*p*(2*c*H-(m-(a:Int)-b)*V),by rw [eq] at D ⊢;grind⟩
  have nd (x : Int) (a1 : 0<x) (a2 : x<2*p) (a3 : 3∣x) : ¬(p:Int)∣x := by
    rintro ⟨d,E⟩
    have s := Int.lt_of_mul_lt_mul_left (a:=(p:Int)) (b:=0) (c:=d) (by grind) (by omega)
    have t := Int.lt_of_mul_lt_mul_left (a:=(p:Int)) (b:=d) (c:=2) (by grind) (by omega)
    rw [show d=1 by omega,Int.mul_one] at E
    exact largeNotSmall hp (by omega) (by omega)
  have t1 := nd V l (by omega) hv
  have t2 := nd (2*H-V) (by omega) (by omega) (by omega)
  have t3 : (p:Int)∣V-H := Zig.remove hp t2 (Zig.remove hp t1
    ⟨12*(2*c*H-(m-(a:Int)-b)*V),by grind⟩)
  by_cases z : V=H
  · exact z
  rcases (show 0<V-H ∨ 0 < -(V-H) by omega) with s|s
  · exact False.elim (smallND hp s (by omega) t3)
  · exact False.elim (smallND hp s (by omega) (Int.dvd_neg.mpr t3))

theorem horizontal (hp : IsPrime p) (lp : 11≤p) (sm : 3*m<p)
    (W : w=p) (H : h=3*(m:Rat)) (l : 0<v) (s : v<h)
    (A : 2*u*h-(h-v)^2=6*p*(a:Rat)) (B : 2*r*h-v^2=6*p*(b:Rat))
    (C : 2*(w-u-r)*v+v^2=6*p*(c:Rat)) : 2*v=h := by
  have D := centered (m:=m) (by rw [W,H];grind) A B C
  have I : h=↑(3*m:Nat) := by rw [H,Rat.natCast_mul,Rat.natCast_ofNat]
  have l1 : 0<2*v := by grind
  obtain ⟨V,Q⟩ := Thin.whole l1 (fun q d => centerIntegral d
    ((integer q _).change I.symm) D)
  have g := Rat.natCast_lt_natCast.mp (show (V:Rat)<↑(2*(3*m):Nat) by
    rw [Rat.natCast_mul,Rat.natCast_ofNat,←I,←Q];grind)
  have j := Rat.natCast_pos.mp (show (0:Rat)<V by rw [←Q];exact l1)
  have z := centerInt (V:=V) (H:=(↑(3*m:Nat):Int)) (m:=m) (a:=a) (b:=b) (c:=c) hp lp
    (by omega) (by omega) (by omega) (by omega) (by
      apply Rat.intCast_inj.mp
      simp only [Rat.intCast_mul,Rat.intCast_natCast,
        Rat.intCast_sub,Rat.intCast_ofNat,←I,←Q]
      exact D)
  rw [Q,I,show V=3*m by omega]
#print axioms horizontal
end Link
