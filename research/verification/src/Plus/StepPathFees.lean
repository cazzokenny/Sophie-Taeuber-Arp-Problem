import Plus.StepNarrowTen
open Poly Trident
open Contact hiding total
open Fork hiding tip
open Narrow04 (p5)
namespace Path04
set_option maxHeartbeats 4300000
variable {q i : Nat} {a b c d C D U X x y t s : Rat}

/-- At ten a whole price has denominator at most five.
Halving the price may introduce a factor of two. -/
theorem awayFive (h : IsPrime q) (v : q≠5) (f : Link.Fee 10 x) : O q x := by
  obtain ⟨i,e⟩ := f
  exact Link.away p5 h v (i:=3*i)
    (by rw [Rat.natCast_mul,Rat.natCast_ofNat];norm_cast at e ⊢;grind)

theorem localFee (h : IsPrime q) (f : Link.Fee 10 x) : Small q x := by
  refine ⟨?_,fun v => awayFive h (by omega) f⟩
  obtain ⟨i,e⟩ := f
  exact fixed h Ten04.free10 ((2*i:Nat):Int)
    (by rw [Rat.intCast_natCast,Rat.natCast_mul,Rat.natCast_ofNat];grind)

theorem halfFee (h : IsPrime q) (f : Link.Fee 10 (2*x)) : soft q x := by
  obtain ⟨i,e⟩ := f
  exact fixed h Ten04.free10 i (by rw [Rat.intCast_natCast];grind)

theorem underThree (v : 1<C+D ∧ C+D<2) (z : 0<D) : endArea C D<3 := by
  unfold endArea
  split
  · have := Rat.mul_lt_mul_of_pos_left (show C+D-1<1 by grind) z
    grind
  have := Rat.mul_lt_mul_of_pos_left (show D+2*C<4-D by grind) z
  have h : 0≤(D-2)*(D-2) := by
    by_cases g : 0≤D-2
    · exact Rat.mul_nonneg g g
    have j : 0≤2-D := by grind
    have := Rat.mul_nonneg j j
    grind
  grind

theorem poleFive (v : properFee 10 x) (l : x<3) : ¬O 5 x := by
  obtain ⟨i,w,_,e⟩ := v
  have z : i<5 := Rat.natCast_lt_natCast.mp (by simp only [Rat.natCast_ofNat] at e ⊢;grind)
  intro h
  have m : ((5:Nat):Rat)*x=↑(3*i:Nat) := by
    rw [Rat.natCast_mul,Rat.natCast_ofNat,Rat.natCast_ofNat];norm_cast at e;grind
  have t := O.divides h m (m:=1) (by decide)
  rw [Nat.pow_one] at t
  exact Junction.nondiv w z ((Junction.cop p5 (by decide : ¬5∣3)).dvd_of_dvd_mul_left t)

structure Edge (b C D : Rat) : Prop where
  tipFee : Link.Fee 10 (endArea C D)
  pairFee : Link.Fee 10 (total b C D)
  pole : ¬O 5 (endArea C D)
  span : 1<C+D ∧ C+D<2

theorem dataOf (v : Path a b c d)
    (f : Fits 10 a b c d) (o : 0≤b+c) : Edge b (1-c) (1-d) := by
  have t := v.last
  have t1 := v.north
  unfold inside at t
  have r : tip (-d) (-c)=endArea (1-c) (1-d) := by
    unfold tip endArea
    rw [show max (-d + -c) 0=0 by grind]
    split
    · rw [show max (-d) 0=0 by grind];grind
    rw [show max (-d) 0= -d by grind];grind
  have k : mid (-d) (-c) (-b)+tip (-d) (-c)=total b (1-c) (1-d) := by
    unfold mid tip total
    rw [show max (-d + -c) 0=0 by grind,show max (-(-c + -b)) 0=b+c by grind]
    by_cases j : 0≤d
    · rw [show max (-d) 0=0 by grind,show max (- -d) 0=d by grind];grind
    rw [show max (-d) 0= -d by grind,show max (- -d) 0=0 by grind];grind

  refine ⟨by rw [←r];exact f.right.fee,by rw [←k];exact addFee f.high.fee f.right.fee,?_,by grind⟩
  apply poleFive (by rw [←r];exact f.right)
  exact underThree (by grind) (by grind)

theorem Edge.T (r : Edge b C D) (h : IsPrime q) :
    Small q (C^2+2*(1-b)*C+D^2-1) := localFee h r.pairFee

theorem Edge.up (r : Edge b C D) (h : IsPrime q) (w : D≤1) :
    soft q (D*(C+D-1)) := by
  apply halfFee h
  have v := r.tipFee
  rw [endArea,if_pos w, Rat.mul_assoc] at v
  exact v

theorem Edge.down (r : Edge b C D) (h : IsPrime q) (w : ¬D≤1) :
    Small q (D*(D+2*C)) := by
  have v := r.tipFee
  rw [endArea,if_neg w] at v
  exact ((localFee h v).add (small (oneO q))).change (by grind)

theorem Edge.both (r : Edge b C D) (h : IsPrime q) (u : O q C) : O q D := by
  by_cases v : D≤1
  · exact nonpole h (u.sub (oneO q)) ((r.up h v).change (by grind))
  exact nonpole h ((twoO q).mul u) (r.down h v).base

theorem Edge.main (r : Edge b C D) : ¬O 5 C := by
  intro w
  have v := r.both p5 w
  apply r.pole
  unfold endArea
  split
  · exact ((twoO _).mul v).mul ((w.add v).sub (oneO _))
  exact (v.mul (v.add ((twoO _).mul w))).sub (oneO _)

end Path04
