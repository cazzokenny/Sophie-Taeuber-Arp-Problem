import Plus.TridentLocal
open Poly Contact Fork
namespace Trident
set_option maxHeartbeats 2200000

/-- P=(a,b), Q=(c,b), R=(c,d) in the open unit hexagon. -/
def inside (x y : Rat) :=
  -1<x ∧ x<1 ∧ -1<y ∧ y<1 ∧ -1<x+y ∧ x+y<1

structure Path (a b c d : Rat) : Prop where
  first : inside a b
  middle : inside c b
  last : inside c d
  east : a<c
  north : b<d

/-- Doubled areas in the two frames at the ends of the path.
The last square in middle corrects the corner when b+c is negative. -/
def tip (a b : Rat) := 2*(1+a)*(1+a+b)-(max a 0)^2-(max (a+b) 0)^2
def mid (a b c : Rat) :=
  2*(1-a)*(1+b)-(max (-a) 0)^2-(1-c)^2+(max (-(b+c)) 0)^2

def properFee (p : Nat) (x : Rat) := ∃ i : Nat,0<i ∧ i<p ∧ p*x=6*i

structure Fits (p : Nat) (a b c d : Rat) : Prop where
  left : properFee p (tip a b)
  low : properFee p (mid a b c)
  high : properFee p (mid (-d) (-c) (-b))
  right : properFee p (tip (-d) (-c))

variable {a b c d C D U x y : Rat} {p q : Nat}
theorem properFee.fee (f : properFee p x) : Link.Fee p x := by
  obtain ⟨i,_,_,g⟩ := f;exact ⟨i,g⟩
theorem addFee (h : Link.Fee p x) (g : Link.Fee p y) : Link.Fee p (x+y) := by
  obtain ⟨i,e⟩ := h;obtain ⟨j,w⟩ := g
  exact ⟨i+j,by rw [Rat.natCast_add];grind⟩

theorem Path.reverse (t : Path a b c d) : Path (-d) (-c) (-b) (-a) := by
  obtain ⟨l,m,r,i,j⟩ := t
  constructor <;> simp only [inside] at * <;> grind
theorem Fits.reverse (f : Fits p a b c d) : Fits p (-d) (-c) (-b) (-a) := by
  refine ⟨f.right,f.high,?_,?_⟩
  · rw [show - -a=a by grind,show - -b=b by grind,show - -c=c by grind];exact f.low
  · rw [show - -a=a by grind,show - -b=b by grind];exact f.left

def endArea (C D : Rat) :=
  if D≤1 then 2*D*(C+D-1) else D*(D+2*C)-1
def total (b C D : Rat) := C^2+2*(1-b)*C+D^2-1

structure Right (p : Nat) (b C D : Rat) : Prop where
  prime : IsPrime p
  large : 11≤p
  tipFee : Link.Fee p (endArea C D)
  pairFee : Link.Fee p (total b C D)
  pole : ¬O p (endArea C D)
  span : 1<C+D ∧ C+D<2

theorem rightData (hp : IsPrime p) (lp : 11≤p) (v : Path a b c d)
    (f : Fits p a b c d) (o : 0≤b+c) : Right p b (1-c) (1-d) := by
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
  refine ⟨hp,lp,by rw [←r];exact f.right.fee,by rw [←k];exact addFee f.high.fee f.right.fee,?_,by grind⟩
  rw [←r]
  obtain ⟨i,l,g,e⟩ := f.right
  exact proper hp lp l g e

theorem Right.T (r : Right p b C D) (h : IsPrime q) :
    Small q (C^2+2*(1-b)*C+D^2-1) := localize r.prime r.large h r.pairFee

theorem Right.up (r : Right p b C D) (h : IsPrime q) (w : D≤1) :
    Small q (D*(C+D-1)) := by
  apply half r.prime r.large h
  have v := r.tipFee
  rw [endArea,if_pos w, Rat.mul_assoc] at v
  exact v

theorem Right.down (r : Right p b C D) (h : IsPrime q) (w : ¬D≤1) :
    Small q (D*(D+2*C)) := by
  have v := r.tipFee
  rw [endArea,if_neg w] at v
  exact ((localize r.prime r.large h v).add (small (oneO q))).change (by grind)

theorem Right.both (r : Right p b C D) (h : IsPrime q) (u : O q C) : O q D := by
  by_cases v : D≤1
  · exact nonpole h (u.sub (oneO q)) ((r.up h v).base.change (by grind))
  exact nonpole h ((twoO q).mul u) (r.down h v).base

theorem Right.main (r : Right p b C D) : ¬O p C := by
  intro w
  have v := r.both r.prime w
  apply r.pole
  unfold endArea
  split
  · exact ((twoO _).mul v).mul ((w.add v).sub (oneO _))
  exact (v.mul (v.add ((twoO _).mul w))).sub (oneO _)
end Trident
