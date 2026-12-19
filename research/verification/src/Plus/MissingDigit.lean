import Plus.MissingUnit
open Poly
namespace Shapes10
set_option maxHeartbeats 1200000

/-- j is the original exponent. e and b are the stored exponent and
    the choice of factor. Peel off two powers in the ramified case. -/
def Digit (p : Nat) (A x : Int) (j : Nat) : Nat → Bool → Prop
  | 0,_ => False
  | e+1,b =>
    (¬ (p:Int) ∣ A ∧ j=e+1 ∧ Root p A j x ∧ (b=true ↔ LeftSign p A j x)) ∨
    ((p:Int) ∣ A ∧ (p:Int) ∣ x ∧
      ((e=0 ∧ ((j=1 ∧ b=true) ∨ (j=2 ∧ b=false))) ∨
       (0<e ∧ ∃ k B t, j=k+2 ∧ A=(p:Int)^2*B ∧ x=(p:Int)*t ∧ Digit p B t k e b)))

variable {p e j k : Nat} {A x y : Int} {b : Bool}
theorem digitExists (hp : IsPrime p) (h : Root p A j x) (l : 0<j) :
    ∃ e b, 0<e ∧ e≤j ∧ Digit p A x j e b := by
  classical
  induction j using Nat.strongRecOn generalizing A x with
  | ind j ih =>
    by_cases d : (p:Int) ∣ A
    · have u : (p:Int) ∣ x := by
        apply Classical.byContradiction;intro w
        apply Zig.noSq hp w
        rw [show x^2=A+x^2-A by grind];exact Int.dvd_sub (leading h l) d
      by_cases a : j=1 ∨ j=2
      · refine ⟨1,decide (j=1),by decide,by omega,?_⟩
        rw [Digit]
        exact .inr ⟨d,u,.inl ⟨rfl, by rcases a with rfl | rfl <;> decide⟩⟩
      let r := j-2
      have rj : j=r+2 := by unfold r;omega
      obtain ⟨v,q⟩ := u
      obtain ⟨w,m⟩ := h
      have eq : A=(p:Int)^2*((p:Int)^r*w-v^2) := by
        rw [q,rj,Int.pow_add] at m;grind
      have f : Root p ((p:Int)^r*w-v^2) r v := ⟨w,by grind⟩
      obtain ⟨i,s,g,t,c⟩ := ih r (by omega) f (by omega)
      refine ⟨i+1,s,by omega,by omega,?_⟩
      rw [Digit]
      exact .inr ⟨d,⟨_,q⟩,.inr ⟨g,r,_,v,rj,eq,q,c⟩⟩
    refine ⟨j,decide (LeftSign p A j x),l,by omega,?_⟩
    cases j with
    | zero => omega
    | succ i => rw [Digit];exact .inl ⟨d,rfl,h,by simp⟩

theorem digitRead (hp : IsPrime p) (u : Digit p A x j e b) (v : Digit p A y k e b) :
    j=k ∧ (p:Int)^e ∣ 2*(x-y) := by
  induction e generalizing A x y j k with
  | zero => rw [Digit] at u;contradiction
  | succ e ih =>
    rw [Digit] at u v
    rcases u with ⟨n,rfl,h,z⟩ | ⟨n,f,r⟩
    · rcases v with ⟨_,rfl,g,w⟩ | ⟨d,_⟩
      · exact ⟨rfl,sameSign hp (by omega) n h g (z.symm.trans w)⟩
      exact False.elim (n d)
    rcases v with ⟨d,_⟩ | ⟨_,g,t⟩
    · exact False.elim (d n)
    rcases r with ⟨rfl,m⟩ | ⟨l,i,B,s,rfl,hx,h,u⟩
    · rcases t with ⟨_,w⟩ | ⟨l,_⟩
      · refine ⟨by grind,?_⟩
        rw [Int.pow_one];exact Int.dvd_mul_of_dvd_right (Int.dvd_sub f g)
      omega
    rcases t with ⟨a,_⟩ | ⟨_,i',B',s',rfl,hy,h',v⟩
    · omega
    have := hp.1
    have ne : (p:Int)^2 ≠ 0 := by rw [show (p:Int)^2=p*(p:Int) by grind];exact Int.mul_ne_zero (by omega) (by omega)
    have q : B=B' := Int.eq_of_mul_eq_mul_left ne (hx.symm.trans hy)
    subst B'
    obtain ⟨rfl,d,eq⟩ := ih u v
    refine ⟨rfl,d,?_⟩
    rw [Int.pow_succ,h,h',show 2*((p:Int)*s-p*s')=p*(2*(s-s')) by grind,eq]
    grind
end Shapes10
