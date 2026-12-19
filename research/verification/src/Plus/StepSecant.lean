import Plus.StepFresh
import Plus.StepTriple
open Poly Peel
namespace Density05
set_option maxHeartbeats 2000000
variable {A B x y z a b c : Rat}

structure Run (A B x y z : Rat) : Prop where
  x0 : 0<x
  y0 : 0<y
  z0 : 0<z
  first : y^2=x^2+A
  last : z^2=x^2+B

def mag (x : Rat) := if x<0 then -x else x
theorem mag_sq (x : Rat) : (mag x)^2=x^2 := by unfold mag;split <;> grind
theorem mag_pos (x : Rat) (h : 0<x^2) : 0<mag x := by
  have : x≠0 := by intro k;rw [k] at h;grind
  unfold mag;split <;> grind

def plus (x y z a b c : Rat) := (x*b*c+a*y*z)/(a^2-x^2)
def minus (x y z a b c : Rat) := (x*b*c-a*y*z)/(a^2-x^2)

theorem secant {v : Rat} (h : y^2=x^2+A) (k : z^2=x^2+B)
    (f : b^2=a^2+A) (g : c^2=a^2+B) (n : a^2-x^2≠0)
    (r : v^2=a^2) :
    ((y*v*c+b*x*z)/(a^2-x^2))^2=((x*b*c+v*y*z)/(a^2-x^2))^2+A := by
  let d := a^2-x^2
  have t : 0<d*d := by
    rcases Rat.le_total (a:=0) (b:=d) with q|q
    · exact Rat.mul_pos (by unfold d at *;grind) (by unfold d at *;grind)
    have := Rat.mul_pos (show 0< -d by unfold d at *;grind) (show 0< -d by unfold d at *;grind)
    grind
  have u (w : Rat) : (w/d)^2*(d*d)=w^2 := by
    rw [show (w/d)^2*(d*d)=(w/d*d)^2 by grind,Rat.div_mul_cancel n]
  apply canc t
  rw [Rat.add_mul,u,u]
  have j : (y*v*c+b*x*z)^2-(x*b*c+v*y*z)^2 =
      (y^2*v^2-x^2*b^2)*(c^2-z^2) := by grind
  rw [r,h,f,g,k] at j
  unfold d at *;grind

theorem secantX {v : Rat} (s : Run A B x y z) (t : Run A B a b c) (w : x<a)
    (l : 0<A) (m : 0<B) (r : v^2=a^2) (o : 0<(x*b*c+v*y*z)/(a^2-x^2)) :
    ExistsX A B ((x*b*c+v*y*z)/(a^2-x^2)) := by
  have f := Rat.mul_pos (show 0<a-x by grind) (show 0<a+x by have := s.x0;grind)
  have n : a^2-x^2≠0 := by grind
  have j := secant s.first s.last t.first t.last n r
  have i := secant s.last s.first t.last t.first n r
  rw [show x*c*b+v*z*y=x*b*c+v*y*z by grind] at i
  have p := Rat.mul_pos o o
  refine ⟨mag ((y*v*c+b*x*z)/(a^2-x^2)),mag ((z*v*b+c*x*y)/(a^2-x^2)),o,
    mag_pos _ (by rw [j];grind),mag_pos _ (by rw [i];grind),?_,?_⟩
  · rw [mag_sq,j]
  rw [mag_sq,i]

theorem Run.bounds (s : Run A B x y z) (l : 1≤A) (m : A<B) :
    x<y ∧ y<z ∧ 1<y ∧ 1<y*z := by
  have e := s.first;have f := s.last
  have a := s.x0;have b := s.y0;have c := s.z0
  have := Rat.mul_pos a a
  have h := Guill05.less a b (by grind)
  have k := Guill05.less b c (by grind)
  have q := Guill05.less (by decide : (0:Rat)<1) b (by grind)
  have := Rat.mul_lt_mul_of_pos_left (show 1<z by grind) b
  exact ⟨h,k,q,by grind⟩

theorem Run.plus (s : Run A B x y z) (t : Run A B a b c) (w : x<a)
    (l : 1≤A) (m : A<B) : ExistsX A B (Density05.plus x y z a b c) := by
  have f := Rat.mul_pos (show 0<a-x by grind) (show 0<a+x by have := s.x0;grind)
  have u := Rat.mul_pos (Rat.mul_pos s.x0 t.y0) t.z0
  have j := Rat.mul_pos (Rat.mul_pos t.x0 s.y0) s.z0
  apply secantX (v:=a) s t w (by grind) (by grind) rfl
  rw [Rat.div_def]
  exact Rat.mul_pos (by grind) (Rat.inv_pos.mpr (by grind))
end Density05
