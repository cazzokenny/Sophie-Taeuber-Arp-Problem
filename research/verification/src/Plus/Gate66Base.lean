import Plus.Gate66Basic

/-! Certifying a homogeneous polynomial by a single large integer evaluation.
The norm bound travels alongside the value. No degree-specific interpolation,
casts from machine arithmetic or plugin axioms enter the proof. -/
open Ring65
namespace Gate66
set_option maxHeartbeats 1500000

def radix : Int := 2^192

/-- The degree is an upper bound in the first variable. Every term has total
degree d. The other two coordinates encode the evaluation at (radix,1)
and an upper bound on the sum of the absolute values of the coefficients. -/
def Enc (x y : Int) : Nat → Int → Int → Nat → Prop
  | 0, z, v, b => z=v ∧ v.natAbs≤b
  | d+1,z,v,b => ∃a t u c, Enc x y d t u c ∧
      z=x*t+a*y^(d+1) ∧ v=radix*u+a ∧ c+a.natAbs≤b

variable {x y z v z' v' : Int} {b c d e : Nat}

theorem encZero (x y : Int) (d : Nat) : Enc x y d 0 0 0 := by
  induction d with
  | zero => exact ⟨rfl,by decide⟩
  | succ d ih => exact ⟨0,0,0,0,ih,by simp,by simp,by decide⟩

theorem encUp (h : Enc x y d z v b) (j : b≤c) : Enc x y d z v c := by
  cases d with
  | zero => exact ⟨h.1,Nat.le_trans h.2 j⟩
  | succ d =>
    obtain ⟨a,t,u,l,g,r,s,m⟩ := h
    exact ⟨a,t,u,l,g,r,s,Nat.le_trans m j⟩

theorem encAdd (h : Enc x y d z v b) (j : Enc x y d z' v' c) :
    Enc x y d (z+z') (v+v') (b+c) := by
  induction d generalizing z v z' v' b c with
  | zero =>
    exact ⟨by rw [h.1,j.1],Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add h.2 j.2)⟩
  | succ d ih =>
    obtain ⟨a,t,u,l,g,rfl,rfl,m⟩ := h
    obtain ⟨a',t',u',l',g',rfl,rfl,m'⟩ := j
    exact ⟨a+a',t+t',u+u',l+l',ih g g',by grind,by grind,by have := Int.natAbs_add_le a a'; omega⟩

theorem encScale (a : Int) (h : Enc x y d z v b) :
    Enc x y d (a*z) (a*v) (a.natAbs*b) := by
  induction d generalizing z v b with
  | zero =>
    exact ⟨congrArg (a*·) h.1,by rw [Int.natAbs_mul];exact Nat.mul_le_mul_left _ h.2⟩
  | succ d ih =>
    obtain ⟨q,t,u,l,g,rfl,rfl,m⟩ := h
    refine ⟨a*q,a*t,a*u,_,ih g,by grind,by grind,?_⟩
    rw [Int.natAbs_mul,←Nat.mul_add]
    exact Nat.mul_le_mul_left _ m

theorem encY (h : Enc x y d z v b) : Enc x y (d+1) (y*z) v b := by
  induction d generalizing z v b with
  | zero =>
    exact ⟨v,0,0,0,encZero _ _ _,by rw [h.1];simp;grind,by simp,by simpa using h.2⟩
  | succ d ih =>
    obtain ⟨a,t,u,l,g,rfl,rfl,m⟩ := h
    exact ⟨a,y*t,u,l,ih g,by rw [Int.pow_succ y (d+1)];grind,rfl,m⟩

theorem encX (h : Enc x y d z v b) : Enc x y (d+1) (x*z) (radix*v) b :=
  ⟨0,z,v,b,h,by simp,by simp,by simp⟩

theorem encYPow (e : Nat) (h : Enc x y d z v b) :
    Enc x y (e+d) (y^e*z) v b := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [Nat.succ_add,Int.pow_succ,show y^e*y*z=y*(y^e*z) by grind]
    exact encY ih

theorem encMul (h : Enc x y d z v b) (j : Enc x y e z' v' c) :
    Enc x y (d+e) (z*z') (v*v') (b*c) := by
  induction d generalizing z v b with
  | zero =>
    rw [Nat.zero_add,h.1]
    exact encUp (encScale v j) (Nat.mul_le_mul_right _ h.2)
  | succ d ih =>
    obtain ⟨a,t,u,l,g,rfl,rfl,m⟩ := h
    have w := encScale a (encYPow (d+1) j)
    rw [Nat.succ_add] at w ⊢
    have r := encUp (encAdd (encX (ih g)) w)
      (show l*c+a.natAbs*c ≤ b*c by rw [←Nat.add_mul];exact Nat.mul_le_mul_right _ m)
    rw [show (x*t+a*y^(d+1))*z'=x*(t*z')+a*(y^(d+1)*z') by grind,
        show (radix*u+a)*v'=radix*(u*v')+a*v' by grind]
    exact r

theorem encSmall (h : Enc x y d z v b) (t : b<radix.natAbs) (j : v=0) : z=0 := by
  induction d generalizing z v b with
  | zero => exact h.1.trans j
  | succ d ih =>
    obtain ⟨a,p,q,l,g,rfl,rfl,m⟩ := h
    have eq : a=0 := by
      apply Classical.byContradiction
      intro w
      have div : radix∣a := ⟨-q,by rw [Int.mul_neg];omega⟩
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr w) (Int.natAbs_dvd_natAbs.mpr div)
      omega
    have q0 : q=0 := (Int.mul_eq_zero.mp (by simpa [eq] using j : radix*q=0)).resolve_left (by decide)
    rw [eq,ih g (by omega) q0];simp

theorem encExact (h : Enc x y d z v b) (j : Enc x y d z' v' c)
    (n : b+c<radix.natAbs) (t : v=v') : z=z' := by
  have g := encAdd h (encScale (-1) j)
  have z0 := encSmall g (by simpa using n) (by rw [t];grind)
  omega
#print axioms encExact
end Gate66
