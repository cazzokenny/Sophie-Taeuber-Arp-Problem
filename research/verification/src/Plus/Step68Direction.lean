import Plus.Step68Residues
import Plus.Step68Affine
open Poly Contact Layer68
namespace Projection68
set_option maxHeartbeats 1300000
variable {x y t : Rat} {u v a b c : Int} {p : Nat}

theorem primitive (x y : Rat) :
    ∃ u v : Int, ∃ t : Rat, u.natAbs.Coprime v.natAbs ∧ x=u*t ∧ y=v*t := by
  by_cases k : y=0
  · exact ⟨1,0,x,by decide,by simp,by simp [k]⟩
  let q := x/y
  have d := q.den_pos
  have r : 0<(q.den:Rat) := Rat.natCast_pos.mpr d
  have i : q*y=x := Rat.div_mul_cancel k
  have j : y/q.den*q.den=y := Rat.div_mul_cancel (by grind)
  refine ⟨q.num,q.den,y/q.den,by rw [Int.natAbs_natCast];exact q.reduced,?_,?_⟩
  · rw [←O.reduced,show q*q.den*(y/q.den)=q*(y/q.den*q.den) by grind,j,i]
  rw [Rat.intCast_natCast];grind

theorem cancel {a v u : Int} (k : u.natAbs.Coprime v.natAbs) (d : u∣a*v) :
    u.natAbs ∣ a.natAbs := by
  have z := Int.natAbs_dvd_natAbs.mpr d
  rw [Int.natAbs_mul] at z
  exact k.dvd_of_dvd_mul_right z

theorem single {a u : Int} (k : u.natAbs ∣ a.natAbs) (n : a≠0) :
    u.natAbs≤a.natAbs := Nat.le_of_dvd (by omega) k

theorem endBound (k : u.natAbs.Coprime v.natAbs)
    (e : a*u^2+b*u*v+c*v^2=0) (n : c≠0) : u.natAbs≤c.natAbs := by
  apply single _ n
  apply cancel (v:=v^2) (by rw [Int.natAbs_pow];exact k.pow_right 2)
  exact ⟨-(a*u+b*v),by grind⟩

theorem linearBound (k : u.natAbs.Coprime v.natAbs) (e : b*u+c*v=0)
    (n : b≠0) (m : c≠0) : u.natAbs+v.natAbs≤b.natAbs+c.natAbs := by
  have t := single (cancel k (a:=c) ⟨-b,by grind⟩) m
  have r := single (cancel k.symm (a:=b) ⟨-c,by grind⟩) n
  omega

theorem missing (k : u.natAbs.Coprime v.natAbs) (e : b*u*v+c*v^2=0)
    (nv : v≠0) (nu : u≠0) (n : b≠0 ∨ c≠0) :
    u.natAbs+v.natAbs≤b.natAbs+c.natAbs := by
  have h : b*u+c*v=0 := Int.eq_of_mul_eq_mul_right nv (by grind)
  apply linearBound k h
  · intro f;rw [f,Int.zero_mul,Int.zero_add] at h
    have := Int.mul_eq_zero.mp h;grind
  intro f;rw [f,Int.zero_mul,Int.add_zero] at h
  have := Int.mul_eq_zero.mp h;grind

theorem primitiveBound (k : u.natAbs.Coprime v.natAbs)
    (e : a*u^2+b*u*v+c*v^2=0) (n : a≠0 ∨ b≠0 ∨ c≠0)
    (A : a.natAbs≤36) (B : b.natAbs≤72) (C : c.natAbs≤36) :
    u.natAbs+v.natAbs≤108 := by
  by_cases nu : u=0
  · subst u;simp [Nat.coprime_iff_gcd_eq_one] at k;omega
  by_cases nv : v=0
  · subst v;simp [Nat.coprime_iff_gcd_eq_one] at k;omega
  by_cases x : a=0
  · have := missing (b:=b) (c:=c) k (by grind) nv nu (by grind);omega
  by_cases y : c=0
  · have := missing (b:=b) (c:=a) k.symm (by grind) nu nv (by grind);omega
  have t := endBound k e y
  have f := endBound (b:=b) (a:=c) k.symm (by grind) x
  omega

theorem poleDvd (hp : IsPrime p) (big : 6<p)
    (e : (p:Rat)*t^2*a=6) : p∣a.natAbs := by
  have u : ¬O p t := by
    intro g
    have z := small.integer (q:=p) (i:=6) ⟨t^2*a,g.sq.mul (O.integer _ _),by grind⟩
    have := Int.natAbs_dvd_natAbs.mpr z
    have f : p∣6 := by simpa using this
    have := Nat.le_of_dvd (by decide : 0<6) f;omega
  have r := largeTimes hp u (y:=p*(t*a)) ((O.integer p 6).change (by grind))
  obtain ⟨v,z,h⟩ := r
  have b : 0<(p:Rat) := Rat.natCast_pos.mpr (by omega)
  have c := Cut68.prodInj b (a:=t*a) (b:=v) (by grind)
  have f := largeTimes hp u (y:=a) (z.change c.symm)
  simpa using Int.natAbs_dvd_natAbs.mpr f.integer
end Projection68
