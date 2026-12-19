import Plus.StepEscape
open Peel
namespace Density05
set_option maxHeartbeats 1800000
variable {A B x y z a b c : Rat}

theorem between (s : Run A B x y z) (t : Run A B a b c) (l : 1≤A) (m : A<B) :
    0<x*(b*c-a^2+x^2) ∧ x*(b*c-a^2+x^2)<z*(y*z) := by
  obtain ⟨u,v,_⟩ := s.bounds l m
  obtain ⟨g,h,_⟩ := t.bounds l m
  have e := s.last;have q := t.last
  have := Rat.mul_lt_mul_of_pos_left h t.y0
  have := Rat.mul_lt_mul_of_pos_right h t.z0
  have := Rat.mul_pos s.x0 s.x0
  have := t.first
  have n := Rat.mul_lt_mul_of_pos_left (show b*c-a^2+x^2<z^2 by grind) s.x0
  have := Rat.mul_lt_mul_of_pos_right u (Rat.mul_pos s.z0 s.z0)
  exact ⟨Rat.mul_pos s.x0 (by grind),by grind⟩

theorem errorTerm (s : Run A B x y z) (t : Run A B a b c)
    (l : 1≤A) (m : A<B) (w : 2*z<a) :
    a<2*(a*y*z-x*(b*c-a^2+x^2)) ∧ a*y*z-x*(b*c-a^2+x^2)<a*z^2 := by
  obtain ⟨u,v⟩ := between s t l m
  obtain ⟨_,k,_,g⟩ := s.bounds l m
  have n := Rat.mul_lt_mul_of_pos_right w (Rat.mul_pos s.y0 s.z0)
  have q := Rat.mul_lt_mul_of_pos_left g t.x0
  have r := Rat.mul_lt_mul_of_pos_right k (Rat.mul_pos t.x0 s.z0)
  grind

theorem stride (s : Run A B x y z) (t : Run A B a b c)
    (l : 1≤A) (m : A<B) (w : 2*z<a) :
    1<2*a*(x-minus x y z a b c) ∧ a*(x-minus x y z a b c)<2*z^2 := by
  obtain ⟨u,v⟩ := errorTerm s t l m w
  obtain ⟨i,j,_⟩ := s.bounds l m
  have h := s.x0;have k := t.x0
  have r := Rat.mul_pos (show 0<a-2*x by grind) (show 0<a+2*x by grind)
  have := Rat.mul_pos h h
  have d : 0<a^2-x^2 := by grind
  have e : minus x y z a b c*(a^2-x^2)=x*b*c-a*y*z :=
    Rat.div_mul_cancel (by grind)
  have f : (x-minus x y z a b c)*(a^2-x^2)=a*y*z-x*(b*c-a^2+x^2) := by grind
  have n := Rat.mul_lt_mul_of_pos_left u k
  have q := Rat.mul_lt_mul_of_pos_left v k
  have := Rat.mul_lt_mul_of_pos_right (show a^2<2*(a^2-x^2) by grind) (Rat.mul_pos s.z0 s.z0)
  refine ⟨Peel.small d ?_,Peel.small d ?_⟩
  · rw [Rat.mul_assoc (2*a),f];grind
  rw [Rat.mul_assoc a,f];grind

theorem Run.minus (s : Run A B x y z) (t : Run A B a b c)
    (l : 1≤A) (m : A<B) (w : x<a) (q : 0<Density05.minus x y z a b c) :
    ExistsX A B (Density05.minus x y z a b c) := by
  have r : Density05.minus x y z a b c=(x*b*c+(-a)*y*z)/(a^2-x^2) := by
    unfold Density05.minus;rw [show x*b*c-a*y*z=x*b*c+(-a)*y*z by grind]
  rw [r] at q ⊢
  exact secantX s t w (by grind) (by grind) (by grind) q
end Density05
