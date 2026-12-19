import Plus.StepLawMoments
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 1800000
variable {q : Nat} {a b c i j : Int}

def weight (q : Nat) (i j a b c x : Int) :=
  (1+a*chi q (x+0))*(1+b*chi q (x+i))*(1+c*chi q (x+(i+j)))

theorem weightNonneg (q : Nat) (i j a b c x : Int)
    (u : a=1 ∨ a= -1) (v : b=1 ∨ b= -1) (w : c=1 ∨ c= -1) :
    0≤weight q i j a b c x := by
  have pos (s y : Int) (h : s=1 ∨ s= -1) : 0≤1+s*chi q y := by
    have := chiSmall q y
    rcases h with rfl|rfl <;> omega
  exact Int.mul_nonneg (Int.mul_nonneg (pos _ _ u) (pos _ _ v)) (pos _ _ w)

theorem expansion (h : IsPrime q) (l : 4<q) (k : Small i j) (a b c : Int) :
    sigma q (weight q i j a b c)=q-(a*b+a*c+b*c)+
      (a*b*c)*sigma q (fun x => chi q (x+0)*chi q (x+i)*chi q (x+(i+j))) := by
  unfold Small at k
  have p : 2<q := by omega
  have u := separate h p (a:=0) (b:=i) (smallUnit (by omega) (by omega))
  have v := separate h p (a:=0) (b:=i+j) (smallUnit (by omega) (by omega))
  have w := separate h p (a:=i) (b:=i+j) (smallUnit (by omega) (by omega))
  unfold corr at u v w
  have g (x : Int) : weight q i j a b c x=
      1+a*chi q (x+0)+b*chi q (x+i)+c*chi q (x+(i+j))+
      (a*b)*(chi q (x+0)*chi q (x+i))+
      (a*c)*(chi q (x+0)*chi q (x+(i+j)))+
      (b*c)*(chi q (x+i)*chi q (x+(i+j)))+
      (a*b*c)*(chi q (x+0)*chi q (x+i)*chi q (x+(i+j))) := by
    unfold weight;grind
  rw [totals _ _ _ g,linear,linear,linear,linear,linear,linear,linear,constantSum,
    u,v,w,translated h p,translated h p,translated h p]
  grind

theorem mixed (h : IsPrime q) (l : 4<q) (k : Small i j)
    (u : a=1 ∨ a= -1) (v : b=1 ∨ b= -1) (w : c=1 ∨ c= -1)
    (g : ¬(a=b ∧ a=c)) : ∃ x, 0<weight q i j a b c x := by
  let s := a*b*c
  have z : (s=1 ∨ s= -1) ∧ a*b+a*c+b*c= -1 ∧ s*s=1 ∧ s*s*s=a*b*c := by
    unfold s
    rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> rcases w with rfl|rfl <;>
      first | decide | exact False.elim (g (by decide))
  have e := nonnegative q _ (fun x => weightNonneg q i j s s s x z.1 z.1 z.1)
  rw [expansion h l k,z.2.2.2,z.2.2.1] at e
  have pos : 0<sigma q (weight q i j a b c) := by
    rw [expansion h l k,z.2.1];omega
  apply Classical.byContradiction;intro f
  have m (x : Int) : weight q i j a b c x=0 := by
    have := weightNonneg q i j a b c x u v w
    have : ¬0<weight q i j a b c x := fun d => f ⟨x,d⟩
    omega
  rw [totals _ _ _ m,zeroMass] at pos
  omega
end Local05
