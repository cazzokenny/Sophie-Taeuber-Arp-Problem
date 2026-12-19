import Plus.StepSelPositive
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000


namespace Arch
variable {d e f i j : Int}

theorem kill {a : Int} {x : Complete} (ha : a≠0)
    (h : (a:Complete)*(x*x)=0) : x=0 := sqZero ((noZero h).resolve_left (castNZ _ ha))

theorem weighted {x y z : Complete} (d₁ : 0<d) (e₁ : 0<e) (f₁ : 0<f)
    (h : (d:Complete)*(x*x)+e*(y*y)+f*(z*z)=0) : x=0 ∧ y=0 ∧ z=0 := by
  have r (a : Int) (k : 0<a) : ∃ t : Complete,t*t=(a:Complete) :=
    positiveRoot (r:=a) (by simpa using Rat.intCast_lt_intCast.mpr k)
  obtain ⟨u,a⟩ := r d d₁
  obtain ⟨v,b⟩ := r e e₁
  obtain ⟨w,c⟩ := r f f₁
  have g := zeroThree (x:=u*x) (y:=v*y) (z:=w*z) (by rw [←a,←b,←c] at h;grind)
  exact ⟨kill (a:=d) (by omega) (by grind),kill (a:=e) (by omega) (by grind),
    kill (a:=f) (by omega) (by grind)⟩

theorem signNeeded (l : 0<i) (k : 0<j) (p : 0<d*e*f)
    (v : HasPoint Real d e f i j) : 0<d*e ∧ 0<f := by
  obtain ⟨⟨t,x,y,z⟩,w,h⟩ := fracIff.mp v
  dsimp only [Live,Fits] at w h
  by_cases g : 0<f
  · exact ⟨Int.pos_of_mul_pos_left p g,g⟩
  have a : d*e<0 := by
    by_cases s : 0≤d*e
    · have := Int.mul_nonpos_of_nonneg_of_nonpos s (by omega : f≤0);omega
    omega
  have b : 0< -f := by by_cases u : f=0;· rw [u] at p;grind
                       omega
  by_cases q : 0<d
  · obtain ⟨u,r,c⟩ := weighted (x:=x) (y:=t) (z:=z) q
      (show 0<i+j by omega) b (by grind)
    have := Int.neg_of_mul_neg_right a q
    have := kill (a:=e) (x:=y) (by omega) (by grind)
    grind
  have s : 0<e := by
    by_cases m : e≤0
    · have := Int.mul_nonneg_of_nonpos_of_nonpos (by omega : d≤0) m;omega
    omega
  obtain ⟨u,r,c⟩ := weighted (x:=y) (y:=t) (z:=z) s k b (by grind)
  have := Int.neg_of_mul_neg_left a s
  have := kill (a:=d) (x:=x) (by omega) (by grind)
  grind

theorem signEnough (l : 0<i) (k : 0<j) (p : 0<d*e) (g : 0<f) :
    HasPoint Real d e f i j := by
  have v : ∃ n : Int,0<d*n ∧ 0<e*(n+4*i) ∧ 0<f*(n+4*(i+j)) := by
    by_cases a : 0<d
    · have b := Int.pos_of_mul_pos_right p a
      exact ⟨1,by omega,Int.mul_pos b (by omega),Int.mul_pos g (by omega)⟩
    have b : e<0 := by
      by_cases u : 0≤e
      · have := Int.mul_nonpos_of_nonneg_of_nonpos u (by omega : d≤0);grind
      omega
    have c : d<0 := by by_cases u : d=0;· rw [u] at p;grind
                       omega
    exact ⟨-4*i-2*j,Int.mul_pos_of_neg_of_neg c (by omega),
      Int.mul_pos_of_neg_of_neg b (by omega),Int.mul_pos g (by omega)⟩
  obtain ⟨n,u,r,t⟩ := v
  obtain ⟨x,hx⟩ := realise u
  obtain ⟨y,hy⟩ := realise r
  obtain ⟨z,hz⟩ := realise t
  exact ⟨⟨2,x,y,z⟩,.inl (by simpa using castNZ Real (by decide : (2:Int)≠0)),
    by dsimp only [Fits];grind⟩

theorem realIff (l : 0<i) (k : 0<j) (p : 0<d*e*f) :
    HasPoint Real d e f i j ↔ 0<d*e ∧ 0<f :=
  ⟨signNeeded l k p,fun h => signEnough l k h.1 h.2⟩
end Arch
end Sel05
