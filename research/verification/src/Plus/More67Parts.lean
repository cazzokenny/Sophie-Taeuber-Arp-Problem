import Plus.More67Base
namespace More67
open Poly Narrow
set_option maxHeartbeats 1400000
variable {a b i j u v s t q c d e f x y : Nat}

structure Parts (u v s t c d e f : Nat) : Prop where
  c₀ : c∈large
  d₀ : d∈large
  e₀ : e∈small
  f₀ : f∈small
  U : ∃w, u=c*w^2
  V : ∃w, v=d*w^2
  S : ∃w, s=e*w^2
  T : ∃w, t=f*w^2
  prod : Sq (6*prime*c*d*e*f)

theorem getLarge (h : 0<x) (w : Sq (x*y*(6*prime)))
    (shared : ∀q, IsPrime q → ¬q∣6 → q∣x → ¬q∣y) :
    ∃c,c∈large ∧ ∃r,x=c*r^2 := by
  obtain ⟨c,r,d,l⟩ := core h w (by
    intro q p g k
    by_cases v : q∣6
    · exact Nat.dvd_trans v (Nat.dvd_mul_right _ _)
    exact False.elim (shared q p v g k))
  exact ⟨c,largeD d,r,l⟩

theorem getSmall (h : 0<x) (w : Sq (x*y*prime*6))
    (n : ¬prime∣x) (shared : ∀q, IsPrime q → ¬q∣6 → q∣x → ¬q∣y) :
    ∃c,c∈small ∧ ∃r,x=c*r^2 := by
  obtain ⟨c,r,d,l⟩ := core (y:=y*prime) (c:=6) h (by rw [←Nat.mul_assoc x];exact w) (by
    intro q p g k
    by_cases v : q∣6
    · exact v
    rcases splitPrime p k with t|t
    · exact False.elim (shared q p v g t)
    have l := Nat.le_of_dvd (by decide : 0<prime) t
    have u := p.1
    by_cases m : q<prime
    · exact False.elim (prime_ok.2 q u m (Nat.mod_eq_zero_of_dvd t))
    rw [show q=prime by omega] at g
    contradiction)
  exact ⟨c,smallD d,r,l⟩

theorem Quad.parts (Q : Quad a b i j u v s t) (pb : 0<b) (unit : ¬prime∣a) :
    ∃c d e f,Parts u v s t c d e f := by
  have r := Q.squared pb
  have m := Q.unitST unit
  have sp : 0<s := by rw [Q.sum];have := Q.up;omega
  obtain ⟨c,hc,w,hw⟩ := getLarge (y:=v*(s*t)) Q.up (by
    rw [show u*(v*(s*t))*(6*prime)=u*v*s*t*(6*prime) by ac_rfl];exact r) (by
    intro q p n x y
    obtain ⟨g,h,_⟩ := Q.disjoint p n
    rcases splitPrime p y with z|z
    · exact g x z
    exact h (Nat.dvd_mul_right_of_dvd x _) z)
  obtain ⟨d,hd,l,hl⟩ := getLarge (y:=u*(s*t)) Q.vp (by
    rw [show v*(u*(s*t))*(6*prime)=u*v*s*t*(6*prime) by ac_rfl];exact r) (by
    intro q p n x y
    obtain ⟨g,h,_⟩ := Q.disjoint p n
    rcases splitPrime p y with z|z
    · exact g z x
    exact h (Nat.dvd_mul_left_of_dvd x _) z)
  obtain ⟨e,he,j₁,hj⟩ := getSmall (y:=u*v*t) sp (by
    rw [show s*(u*v*t)*prime*6=u*v*s*t*(6*prime) by ac_rfl];exact r)
    (fun z => m (Nat.dvd_mul_right_of_dvd z _)) (by
    intro q p n x y
    obtain ⟨_,h,g⟩ := Q.disjoint p n
    rcases splitPrime p y with z|z
    · exact h z (Nat.dvd_mul_right_of_dvd x _)
    exact g x z)
  obtain ⟨f,hf,k,hk⟩ := getSmall (y:=u*v*s) Q.tp (by
    rw [show t*(u*v*s)*prime*6=u*v*s*t*(6*prime) by ac_rfl];exact r)
    (fun z => m (Nat.dvd_mul_left_of_dvd z _)) (by
    intro q p n x y
    obtain ⟨_,h,g⟩ := Q.disjoint p n
    rcases splitPrime p y with z|z
    · exact h z (Nat.dvd_mul_left_of_dvd x _)
    exact g z x)
  refine ⟨c,d,e,f,hc,hd,he,hf,⟨w,hw⟩,⟨l,hl⟩,⟨j₁,hj⟩,⟨k,hk⟩,?_⟩
  have pos {x y z : Nat} (h : 0<x) (r : x=y*z^2) : 0<z := by
    by_cases g : z=0
    · simp [g] at r;omega
    omega
  apply strip (Nat.mul_pos (Nat.mul_pos (pos Q.up hw) (pos Q.vp hl))
    (Nat.mul_pos (pos sp hj) (pos Q.tp hk)))
  rw [hw,hl,hj,hk] at r
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow]
  apply Eq.mp _ r
  apply congrArg Sq
  ac_rfl
end More67
