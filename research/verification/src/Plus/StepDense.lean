import Plus.StepStride
open Poly Peel Gaps05
namespace Density05
set_option maxHeartbeats 1800000
variable {A B x y z a b c L R : Rat}

theorem unpack (h : ExistsX A B x) : ∃ y z, Run A B x y z := by
  obtain ⟨y,z,r,s,t,u,v⟩ := h
  exact ⟨y,z,r,s,t,u,v⟩

theorem walk (l : 1≤A) (m : A<B) (s : Run A B x y z)
    (t : Run A B a b c) (p : 0≤L) (u : L<R) (start : L<x)
    (w : 2*z<a) (d : 2*z^2<a*(R-L)) :
    ∃ r, ExistsX A B r ∧ L<r ∧ r<R := by
  obtain ⟨n,h⟩ := arch (2*a*x)
  suffices ∀ k : Nat, ∀ r f g : Rat, Run A B r f g → L<r → r≤x → 2*a*r<k →
      ∃ v, ExistsX A B v ∧ L<v ∧ v<R from this n x y z s start (by grind) h
  intro k
  have ta := t.x0
  induction k with
  | zero =>
    intro r f g y v _ e
    have := Rat.mul_pos (show 0<2*a by grind) y.x0
    simp at e;grind
  | succ k ih =>
    intro r f g h v q e
    by_cases done : r<R
    · exact ⟨r,⟨f,g,h.x0,h.y0,h.z0,h.first,h.last⟩,v,done⟩
    have g1 := h.last;have z1 := s.last
    have r1 := h.x0;have x1 := s.x0;have g0 := h.z0;have z0 := s.z0
    have := Rat.mul_nonneg (show 0≤x-r by grind) (show 0≤x+r by grind)
    have gg : g^2≤z^2 := by grind
    have gz : g≤z := by
      by_cases n : g≤z
      · exact n
      have := Rat.mul_pos (show 0<g-z by grind) (show 0<g+z by grind);grind
    obtain ⟨i,j⟩ := stride h t l m (by grind)
    let b' := Density05.minus r f g a b c
    have lo : L<b' := by
      apply Peel.small ta
      have := Rat.mul_le_mul_of_nonneg_left (show R≤r by grind) (Rat.le_of_lt ta)
      unfold b';grind
    have hi : b'<r := by apply Peel.small ta;unfold b';grind
    have rg := h.bounds l m
    obtain ⟨f',g',f1⟩ := unpack (h.minus t l m (by grind) (show 0<b' by grind))
    rw [Peel.cast1] at e
    exact ih b' f' g' f1 lo (by grind) (by unfold b';grind)

theorem dense {I J r s t v : Int} (l : 1≤(I:Rat)) (m : (I:Rat)<J)
    (h : Grid I J r s t v) (p : 0≤L) (u : L<R) :
    ∃ x, ExistsX I J x ∧ L<x ∧ x<R := by
  obtain ⟨x,f,gt⟩ := unbounded l m h (show 0<R by grind)
  obtain ⟨y,z,e⟩ := unpack f
  have n := e.z0
  have k : 0<2*z^2 := by have := Rat.mul_pos n n;grind
  have t1 : 0<R-L := by grind
  have k1 : 0<2*z^2/(R-L) := by
    rw [Rat.div_def];exact Rat.mul_pos k (Rat.inv_pos.mpr t1)
  obtain ⟨a,o,r1⟩ := unbounded l m h (show 0<2*z+2*z^2/(R-L) by grind)
  obtain ⟨b,c,g⟩ := unpack o
  exact walk l m e g p u (by grind) (by grind) ((Rat.div_lt_iff t1).mp (by grind))

theorem shifts {p : Nat} {i j : Int} (h : Parameters p i j) :
    1≤(↑(6*i*p:Int):Rat) ∧ (↑(6*i*p:Int):Rat)<(↑(6*(i+j)*p:Int):Rat) := by
  have u := h.il;have v := h.jl;have t := h.large
  have a := Int.mul_pos (show (0:Int)<i by omega) (show (0:Int)<p by omega)
  have b := Int.mul_pos (show (0:Int)<j by omega) (show (0:Int)<p by omega)
  exact ⟨by rw [←Rat.intCast_one];apply Rat.intCast_le_intCast.mpr;grind,
    Rat.intCast_lt_intCast.mpr (by grind)⟩

theorem density {p : Nat} {i j : Int} (h : Parameters p i j) (g : Gaps p i j)
    (l : 0≤L) (r : L<R) :
    ∃ x y z : Rat, L<x ∧ x<R ∧ 0<y ∧ 0<z ∧ y^2-x^2=6*i*p ∧ z^2-y^2=6*j*p := by
  obtain ⟨_,_,_,_,f⟩ := initial h g
  obtain ⟨x,⟨y,z,_,a,b,u,v⟩,w,t⟩ := dense (shifts h).1 (shifts h).2 f l r
  simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_ofNat,Rat.intCast_natCast] at u v
  exact ⟨x,y,z,w,t,a,b,by grind,by grind⟩
#print axioms density
end Density05
