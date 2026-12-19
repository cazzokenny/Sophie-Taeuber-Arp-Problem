import Plus.TrapShape
open Poly Peel Contact Fork
namespace Link
set_option maxHeartbeats 2500000

/- Scale all lengths by p. The parent then has side lengths p and 3m
and a unit of doubled area is 6p. In the mixed case take the two
horizontal offsets u,r and vertical offset v. -/
variable {u v w h r : Rat} {p m a b c q : Nat}

theorem cross (M : w*h=3*p*(m:Rat))
    (B : 2*r*h-v^2=6*p*(b:Rat)) (C : 2*(w-u-r)*v+v^2=6*p*(c:Rat)) :
    v^2*(v-h)+2*u*v*h=6*p*((m-(b:Rat))*v-c*h) := by
  have f := congrArg (fun x : Rat => x*v) B
  have g := congrArg (fun x : Rat => x*h) C
  have j := congrArg (fun x : Rat => x*v) M
  dsimp only at f g j
  grind

theorem mixedIntegral (hq : IsPrime q) (H : O q h)
    (A : u*(u+2*v)=6*p*(a:Rat))
    (D : v^2*(v-h)+2*u*v*h=6*p*((m-(b:Rat))*v-c*h)) : O q v := by
  by_cases y : O q v
  · exact y
  have i := inverse hq y
  have e := Rat.mul_inv_cancel v (nz y)
  have j : O q (u*v⁻¹) := by
    by_cases z : O q u
    · exact z.mul i
    have f := O.cancel hq z (((sixO q).mul (integer q p)).mul (integer q a) |>.change A.symm)
    exact ((f.mul i).sub (twoO q)).change (by grind)
  have f := (((sixO q).mul (integer q p)).mul
    ((((integer q m).sub (integer q b)).mul i).sub (((integer q c).mul H).mul i.sq)))
  apply ((f.add H).sub (((twoO q).mul j).mul H)).change
  have k := congrArg (fun x : Rat => x*v⁻¹^2) D
  dsimp only at k
  grind

theorem monic (hq : IsPrime q) (v0 : O q v) (A : u*(u+2*v)=6*p*(a:Rat)) :
    O q u := by
  by_cases z : O q u
  · exact z
  have f := O.cancel hq z (((sixO q).mul (integer q p)).mul (integer q a) |>.change A.symm)
  exact (f.sub ((twoO _).mul v0)).change (by grind)

theorem smallND (_hp : IsPrime p) {k : Int} (l : 0<k) (g : k<p) : ¬(p:Int)∣k := by
  intro z
  have := Int.le_of_dvd l z;omega

theorem cubeND {k : Int} (hp : IsPrime p) (w : (p:Int)∣k^3) : (p:Int)∣k := by
  by_cases z : (p:Int)∣k
  · exact z
  rw [show k^3=k*(k*k) by grind] at w
  exact Zig.remove hp z (Zig.remove hp z w)

theorem mixedInt {U V H : Int} (hp : IsPrime p) (lp : 11≤p)
    (dim : H=p ∨ H=3*m) (size : H≤p)
    (l : 0<V) (s : 0<U) (f : U+V≤H)
    (A : U*(U+2*V)=6*p*(a:Int))
    (D : V^2*(V-H)+2*U*V*H=6*p*((m-(b:Int))*V-c*H)) : False := by
  rcases dim with t|t
  · subst H
    exact smallND hp l (by omega) (cubeND hp
      ⟨6*((m-(b:Int))*V-c*p)+V^2-2*U*V,by grind⟩)
  · have hv : (3:Int)∣V := cubeND (p:=3) (k:=V) (by constructor;decide;intro i l h;rw [show i=2 by omega];decide)
      ⟨2*p*((m-(b:Int))*V-c*H)+m*(V^2-2*U*V),by rw [t] at D ⊢;grind⟩
    have e : (p:Int)∣U+2*V := Zig.remove hp (smallND hp s (by omega)) ⟨6*a,by grind⟩
    obtain ⟨j,E⟩ := e
    have one : j=1 := by
      have s1 := Int.lt_of_mul_lt_mul_left (a:=(p:Int)) (b:=0) (c:=j) (by grind) (by omega)
      have s2 := Int.lt_of_mul_lt_mul_left (a:=(p:Int)) (b:=j) (c:=2) (by grind) (by omega)
      omega
    rw [one,Int.mul_one] at E
    have K : U=6*(a:Int) := Int.eq_of_mul_eq_mul_left (show (p:Int)≠0 by omega)
      (by rw [E] at A;grind)
    exact largeNotSmall hp (by omega) (by omega)
theorem mixedEnds (hp : IsPrime p) (lp : 11≤p) (sm : 3*m<p)
    (dims : (h=p ∧ w=3*(m:Rat)) ∨ (h=3*(m:Rat) ∧ w=p))
    (l : 0<v) (s : 0<u) (f : u+v≤h)
    (A : u*(u+2*v)=6*p*(a:Rat))
    (B : 2*r*h-v^2=6*p*(b:Rat)) (C : 2*(w-u-r)*v+v^2=6*p*(c:Rat)) : False := by
  have M : w*h=3*p*(m:Rat) := by rcases dims with d|d <;> grind
  have D := cross M B C
  obtain ⟨H,hH,dH⟩ : ∃ H : Nat, h=H ∧ (H=p ∨ H=3*m) := by
    rcases dims with d|d
    · exact ⟨p,d.1,.inl rfl⟩
    · exact ⟨3*m,by rw [Rat.natCast_mul,Rat.natCast_ofNat,d.1],.inr rfl⟩
  have ov : ∀ q, IsPrime q → O q v :=
    fun q g => mixedIntegral g ((integer q H).change hH.symm) A D
  obtain ⟨V,rfl⟩ := Thin.whole l ov
  obtain ⟨U,rfl⟩ := Thin.whole s (fun q g => monic g (ov q g) A)
  have i := Rat.natCast_pos.mp l
  have j := Rat.natCast_pos.mp s
  rw [hH,←Rat.natCast_add] at f
  have k := Rat.natCast_le_natCast.mp f
  apply mixedInt (U:=U) (V:=V) (H:=H) (m:=m) (a:=a) (b:=b) (c:=c) hp lp
    (by omega) (by omega) (by omega) (by omega) (by omega)
  all_goals apply Rat.intCast_inj.mp
  all_goals simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_natCast,
    Rat.intCast_sub,Rat.intCast_pow,Rat.intCast_ofNat,←hH]
  · exact A
  · exact D
#print axioms mixedEnds
end Link
