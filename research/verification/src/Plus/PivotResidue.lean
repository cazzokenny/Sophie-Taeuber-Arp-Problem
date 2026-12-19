import Plus.PivotFrame
open Poly Poly.Edge Contact Fork
namespace Two20
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m : Int} {ps : List Box} {q C D : Box}


theorem selectResidue (h : 0<s) (hp : 0<u) (hr : r=1 ∨ r=2)
    (lo : -2*s<x) (hi : x<2*s) (v : u≤r*s)
    (w : u*x=(r+3*m)*s^2) :
    (s≤x ∧ u*x=r*s^2) ∨ (r=2 ∧ 2*x≤ -s ∧ u*x= -(s^2)) := by
  have a := Int.mul_lt_mul_of_pos_left lo hp
  have b := Int.mul_lt_mul_of_pos_left hi hp
  have c := Int.mul_le_mul_of_nonneg_right v (show 0≤s by omega)
  have d : 0<s^2 := by have := Int.mul_pos h h;grind
  have l : -2*r<r+3*m := by
    by_cases k : -2*r<r+3*m
    · exact k
    have := Int.mul_le_mul_of_nonneg_right (show r+3*m≤ -2*r by omega) (show 0≤s^2 by omega)
    grind
  have t : r+3*m<2*r := by
    by_cases k : r+3*m<2*r
    · exact k
    have := Int.mul_le_mul_of_nonneg_right (show 2*r≤r+3*m by omega) (show 0≤s^2 by omega)
    grind
  rcases (show m=0 ∨ r=2 ∧ m= -1 by omega) with k|⟨k,j⟩
  · left;subst m
    have : s≤x := by
      by_cases z : x<s
      · have := Int.mul_lt_mul_of_pos_left z hp;grind
      omega
    exact ⟨this,by grind⟩
  right;subst m;subst r
  have : 2*x≤ -s := by
    by_cases z : -s<2*x
    · have := Int.mul_lt_mul_of_pos_left z hp;grind
    omega
  exact ⟨rfl,this,by grind⟩

def Aligned (s k : Int) (C D : Box) :=
  ∃ t : Int,0≤t ∧ t+k≤s ∧ C.d=s ∧ D.c= -s ∧
    C.a=t-s ∧ C.f=t+k ∧ D.e=t-s ∧ D.b=t+k

theorem capPlace (g : EqualGrid s p ps) (e : exceptions ps=[C,D]) (f : Caps C D k)
    (a : s≤dx C D k) (b : s≤dz C D k) : Aligned s k C D := by
  have v := f.extent g e
  have h := limits g (inPair e).1
  have t := limits g (inPair e).2
  unfold dx dz at *
  obtain ⟨_,_,_,_,_⟩ := f
  exact ⟨C.a+s,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

def Skew (s k : Int) (p : Nat) (C D : Box) :=
  ∃ t : Int, s≤2*t ∧ t<s ∧ (p:Int)*k*t=s^2 ∧
    ((dx C D k= -t ∧ dz C D k= -t ∧ C.d-D.c= -2*t) ∨
     (dx C D k= -t ∧ dz C D k=2*t ∧ C.d-D.c=t) ∨
     (dx C D k=2*t ∧ dz C D k= -t ∧ C.d-D.c=t))

theorem reduction (g : EqualGrid s p ps) (e : exceptions ps=[C,D]) (f : Caps C D k)
    (h : (p:Int)=3*m+r) (z : r=1 ∨ r=2) (v : (p:Int)*k≤r*s) (w : 0<p) :
    ((p:Int)*k=r*s ∧ Aligned s k C D) ∨ (r=2 ∧ Skew s k p C D) := by
  have b := countsAlong g e 0 f.torque.1
  have c := countsAlong g e 2 f.torque.2
  let j := fun i => m-((p:Int)-2-touching i ps)
  have eq (i) : (p:Int)-3*((p:Int)-2-touching i ps)=r+3*j i := by unfold j;omega
  rw [eq 0] at b;rw [eq 2] at c
  have u := Int.mul_pos (show 0<(p:Int) by omega) f.pos
  obtain ⟨x1,x2,y1,y2,a,t⟩ := f.extent g e
  have h1 := selectResidue g.side u z x1 x2 v b
  have h2 := selectResidue g.side u z y1 y2 v c
  have q := g.side
  rcases h1 with ⟨l,o⟩|⟨rfl,l,o⟩
  · rcases h2 with ⟨i,j⟩|⟨rfl,i,j⟩
    · left
      have y : dx C D k=s := by omega
      exact ⟨Int.eq_of_mul_eq_mul_right (show s≠0 by omega) (by rw [y] at o;grind),capPlace g e f l i⟩
    have p1 : dx C D k=2*(-dz C D k) := Int.eq_of_mul_eq_mul_left (show (p:Int)*k≠0 by omega) (by grind)
    exact .inr ⟨rfl,-dz C D k,by omega,by omega,by grind,.inr (.inr ⟨p1,by omega,by omega⟩)⟩
  right
  rcases h2 with ⟨i,j⟩|⟨_,i,j⟩
  · have p1 : dz C D k=2*(-dx C D k) := Int.eq_of_mul_eq_mul_left (show (p:Int)*k≠0 by omega) (by grind)
    exact ⟨rfl,-dx C D k,by omega,by omega,by grind,.inr (.inl ⟨by omega,p1,by omega⟩)⟩
  have p1 : dz C D k=dx C D k := Int.eq_of_mul_eq_mul_left (show (p:Int)*k≠0 by omega) (by grind)
  have A := limits g (inPair e).1
  have B := limits g (inPair e).2
  have K := g.ok _ (inPair e).1;have H := g.ok _ (inPair e).2;unfold Box.ok at K H
  exact ⟨rfl,-dx C D k,by omega,by omega,by grind,.inl ⟨by omega,by omega,by omega⟩⟩
end Two20
