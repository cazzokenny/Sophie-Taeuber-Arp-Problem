import Plus.StepLawCharts
import Plus.StepLawPeriodic
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 2000000
variable {q : Nat} {d e f i j t : Int}

theorem two : IsPrime 2 := ⟨by decide,by intros;omega⟩
theorem three : IsPrime 3 := ⟨by decide,by intro d h k;rw [show d=2 by omega];decide⟩

theorem atOne (hp : IsPrime q)
    (b : AllPowers q e (d+i*t^2)) (c : AllPowers q f (d+(i+j)*t^2)) :
    Projective q d e f i j := by
  have := hp.1
  intro n
  obtain ⟨y,k⟩ := b n
  obtain ⟨z,l⟩ := c n
  refine ⟨t,1,y,z,.inr (.inl (smallUnit (by decide) (by omega))),?_⟩
  simpa only [Equations,Int.one_pow,Int.mul_one] using And.intro k l

theorem forced2 (g : AtPole 2 d e f i j) : pole2 d e f i j=true := by
  obtain ⟨u,v,w,h⟩ := g
  obtain ⟨r,x,y,z,⟨a,b,c⟩,k,l⟩ := h 4
  change 2∣d at u
  change 2∣e at v
  change 2∣f at w
  change 16∣d*x^2+i*(2*r)^2-e*y^2 at k
  change 16∣d*x^2+(i+j)*(2*r)^2-f*z^2 at l
  have eq (m n : Int) (p : 2∣m) (s : ¬2∣n) : 16∣m*n^2-m := by
    obtain ⟨o,rfl⟩ := p
    have := Zig.sq8 n
    obtain ⟨b,k⟩ := (show 8∣n^2-1 by omega)
    exact ⟨o*b,by grind⟩
  have A := eq _ _ u a
  have B := eq _ _ v b
  have C := eq _ _ w c
  have r₀ := Zig.sq8 r
  have near (m : Int) (s : 4∣r^2-m) (n : Int) : 16∣n*(2*r)^2-(4*n)*m := by
    obtain ⟨b,t⟩ := s
    exact ⟨n*b,by grind⟩
  simp only [pole2,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
  refine ⟨by omega,?_⟩
  rcases (show 4∣r^2-0 ∨ 4∣r^2-1 by omega) with s|s
  · have := near _ s i;have := near _ s (i+j);left;omega
  have := near _ s i;have := near _ s (i+j);right;omega

theorem forced3 (g : AtPole 3 d e f i j) : pole3 d e f=true := by
  obtain ⟨u,v,w,h⟩ := g
  obtain ⟨r,x,y,z,⟨a,b,c⟩,k,l⟩ := h 2
  change 9∣d*x^2+i*(3*r)^2-e*y^2 at k
  change 9∣d*x^2+(i+j)*(3*r)^2-f*z^2 at l
  have eq (m n : Int) (p : 3∣m) (s : ¬3∣n) : 9∣m*n^2-m := by
    obtain ⟨o,rfl⟩ := p
    have a : 3∣n^2-1 := by
      rw [Int.dvd_iff_emod_eq_zero,show n^2=n*n by grind,Int.sub_emod,Int.mul_emod]
      rcases (show n%3=1 ∨ n%3=2 by omega) with u|u <;> rw [u] <;> decide
    obtain ⟨b,t⟩ := a
    exact ⟨o*b,by grind⟩
  have A := eq _ _ u a
  have B := eq _ _ v b
  have C := eq _ _ w c
  have m (v : Int) : 9∣v*(3*r)^2 := ⟨v*r^2,by grind⟩
  have := m i;have := m (i+j)
  simp only [pole3,Bool.and_eq_true,beq_iff_eq]
  omega
end Local05
