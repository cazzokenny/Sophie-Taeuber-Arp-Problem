import Plus.StepLawTest
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 1800000
variable {x d a : Int}

theorem reachTwo {u v c : Int} (n : u%2=1)
    (w : 8*(v*c^2)∣a-v*c^2*u) : AllPowers 2 (v*u) a := by
  obtain ⟨k,h⟩ := w
  rw [show a=v*(u+8*k)*c^2 by grind]
  exact multiply 2 v c (liftTwo n (by omega))

theorem good2 (r : ¬4∣d) (k : at2 d a=true) (l : ¬32∣a) : AllPowers 2 d a := by
  unfold at2 at k
  split at k
  next h =>
    simp only [Bool.or_eq_true,beq_iff_eq] at k
    rcases k with e|(e|e)|e
    · omega
    · simpa only [Int.one_mul] using reachTwo (a:=a) (v:=1) (c:=1) h (by
        rw [show 8*(1*1^2:Int)=8 by decide,show 1*(1:Int)^2*d=d by grind];omega)
    · simpa only [Int.one_mul] using reachTwo (a:=a) (v:=1) (c:=2) h (by
        rw [show 8*(1*2^2:Int)=32 by decide,show 1*(2:Int)^2*d=4*d by grind];omega)
    simpa only [Int.one_mul] using reachTwo (a:=a) (v:=1) (c:=4) h (by
      rw [show 8*(1*4^2:Int)=128 by decide,show 1*(4:Int)^2*d=16*d by grind];omega)
  next h =>
    obtain ⟨u,rfl⟩ := (show 2∣d by omega)
    have b : u%2=1 := by omega
    simp only [Bool.or_eq_true,beq_iff_eq] at k
    rcases k with e|e|e
    · omega
    · apply reachTwo (c:=1) b
      rw [show 8*(2*1^2:Int)=16 by decide,show 2*(1:Int)^2*u=2*u by grind];omega
    apply reachTwo (c:=2) b
    rw [show 8*(2*2^2:Int)=64 by decide,show 2*(2:Int)^2*u=8*u by grind];omega

theorem primeThree : IsPrime 3 := Guill05.primeTest 3 (by decide) (by decide)

theorem oddThree (d0 : ¬3∣d) (e : a%3=d%3) : AllPowers 3 d a :=
  liftOdd primeThree (by decide) d0 (by omega) ⟨1,by rw [show d*1^2=d by grind];omega⟩

theorem good3 (r : ¬9∣d) (k : at3 d a=true) (l : ¬9∣a) : AllPowers 3 d a := by
  unfold at3 at k
  split at k
  next h =>
    obtain ⟨u,rfl⟩ := (show 3∣d by omega)
    simp only [Bool.or_eq_true,beq_iff_eq] at k
    obtain ⟨y,rfl⟩ := (show 3∣a by omega)
    have g := oddThree (d:=u) (a:=y) (by omega) (by omega)
    simpa only [Int.one_pow,Int.mul_one] using multiply 3 3 1 g
  next h =>
    simp only [Bool.or_eq_true,beq_iff_eq] at k
    exact oddThree (by omega) (by omega)
end Local05
