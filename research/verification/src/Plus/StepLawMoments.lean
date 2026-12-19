import Plus.StepLawCorrelation
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 1000000
variable {q : Nat} {a b : Int}

theorem diagonal (h : IsPrime q) : corr q 0 0=(q:Int)-1 := by
  unfold corr
  have g : ∀ x, chi q (x+0)*chi q (x+0)=1+(-1)*spike q x := by
    intro x;rw [Int.add_zero,spike]
    by_cases e : (q:Int)∣x
    · rw [chi,if_pos e,if_pos e];decide
    rw [chiSq e,if_neg e];decide
  rw [totals _ _ _ g,linear,constantSum,spikeSum h];omega

theorem corrSum (h : IsPrime q) (l : 2<q) : sigma q (corr q 0)=0 := by
  have e := switch q (fun b x => chi q (x+0)*chi q (x+b))
  apply Eq.trans e
  have z (x : Int) : sigma q (fun b => chi q (x+0)*chi q (x+b))=0 := by
    rw [scales,totals _ _ (fun b => chi q (b+x)) (by intro b;rw [Int.add_comm x]),
        translated h l x,Int.mul_zero]
  exact (totals _ _ _ z).trans (zeroMass q)

theorem separate (h : IsPrime q) (l : 2<q) (u : ¬(q:Int)∣b-a) :
    corr q a b= -1 := by
  rw [corrSame h l u]
  let K := corr q 0 1
  have m (x : Int) : corr q 0 x=K+((q:Int)-1-K)*spike q x := by
    by_cases z : (q:Int)∣x
    · have g : corr q 0 x=corr q 0 0 := by
        apply totals;intro y
        rw [chiCongr h l (a:=y+x) (b:=y+0) (Zig.viaD z (by grind))]
      rw [g,diagonal h,spike,if_pos z];omega
    rw [spike,if_neg z,Int.mul_zero,Int.add_zero]
    exact corrSame h l (by simpa using z)
  have r := corrSum h l
  rw [totals _ _ _ m,linear,constantSum,spikeSum h] at r
  have g : ((q:Int)-1)*(K+1)=0 := by grind
  have := (Int.mul_eq_zero.mp g).resolve_left (by omega)
  show K= -1
  omega
end Local05
