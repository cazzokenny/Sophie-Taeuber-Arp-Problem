import Plus.StepArmAngles
open Poly Peel Junction
open Few (SepX SepY SepZ Part Central)
namespace Arm05
set_option maxHeartbeats 2200000
variable {p q r : Box} {s w h : Int} {k : Nat}


variable {n : Nat} {ps : List Box} {t : Int}

theorem Fourth.rigid (u : Fourth s k w h) (z : 0<s) : Rigid s k 4 w h := by
  rcases u with ⟨rfl|rfl,A,B⟩|⟨rfl,A,B⟩
  · exact rigidOf (d:=13) (a:=12) (b:=13) (c:=17) z (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) A (by rw [B])
  · exact rigidOf (d:=17) (a:=12) (b:=17) (c:=20) z (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) A (by rw [B])
  exact rigidOf (d:=85) (a:=75) (b:=68) (c:=101) z (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_cast;omega) (by norm_cast;omega)

theorem fifthRigid (u : 17*w=15*s) (z : 0<s) : Rigid s 17 5 w s := by
  exact rigidOf (d:=17) (a:=15) (b:=17) (c:=22) z (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) u rfl

theorem centered (d : Rigid s k n w h) (hp : IsPrime k) (l : 11≤k) (z : 0<s)
    (o : w≤h) (a : 0<t) (c : 2*t≤w+h) (g : Bar s k n w h)
    (u : Part s k (cap w h t) ps) : w<t ∧ 2*t=w+h ∧ n=4 ∧ ps.length=2 := by
  obtain ⟨w0,h0,_,_,m⟩ := g.data z (by omega)
  obtain ⟨r,b⟩ := weightBound u z l w0 a c o m
  have e := u.weightOf
  unfold Junction.weight at e
  have N := d.lower;have U := d.upper
  have v : w<t := by
    apply Classical.byContradiction;intro x
    rw [capSmall (by omega : t≤w)] at e
    exact noTriangleMass hp l a z r (by omega) e
  rw [capArea (by omega : w≤t)] at e
  have y := Int.mul_pos (Int.mul_pos (show (0:Int)<k by omega) w0) (show 0<t-w by omega)
  have j : ps.length≠1 := by
    intro J
    rw [J] at e
    have := d.left
    norm_cast at e;grind
  have T : ps.length=2 := by omega
  rw [T] at e
  norm_cast at e
  have M : n=4 := by
    by_cases J : n=5
    · have := (d.five J).1;grind
    omega
  rw [M] at m
  norm_cast at m
  have K := Int.mul_pos (show (0:Int)<k by omega) w0
  have J : 2*t-w=h := Int.eq_of_mul_eq_mul_left (show (k:Int)*w≠0 by omega) (by grind)
  exact ⟨v,by omega,M,T⟩
#print axioms centered

end Arm05
