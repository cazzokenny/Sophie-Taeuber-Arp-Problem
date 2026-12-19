import Plus.StepLawPole
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 2500000
variable {a b c d e f i j : Int}

theorem move2 (g : Same2 d a) (h : Same2 e b) (v : Same2 f c)
    (k : pole2 d e f i j=true) : pole2 a b c i j=true := by
  simp only [pole2,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at k ⊢
  obtain ⟨⟨⟨r,s⟩,t⟩,k⟩ := k
  have A := g.2 r
  have B := h.2 s
  have C := v.2 t
  refine ⟨by omega,?_⟩
  rw [←A,←B,←C,show (a+4*i)%16=(d+4*i)%16 by omega,
    show (a+4*(i+j))%16=(d+4*(i+j))%16 by omega]
  exact k

theorem root2 (x y : Int) (u : ¬4∣x) (w : x%2=0) (z : y%16=x%16) :
    AllPowers 2 x y := by
  apply good2 u _ (by omega)
  simp only [at2,if_neg (show x%2≠1 by omega),Bool.or_eq_true,beq_iff_eq]
  exact .inr (.inl z)

theorem reverse2 (g : Same2 d a) : Same2 a d :=
  ⟨g.1.symm,fun w => (g.2 (by have := g.1;omega)).symm⟩

theorem poleTwo (_l : ¬4∣d) (m : ¬4∣e) (n : ¬4∣f) (k : pole2 d e f i j=true) :
    Projective 2 d e f i j := by
  simp only [pole2,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at k
  obtain ⟨⟨⟨_,s⟩,t⟩,k⟩ := k
  rcases k with ⟨u,w⟩|⟨u,w⟩
  · apply atOne two (t:=0)
    · apply root2 _ _ m s;simpa using u
    apply root2 _ _ n t;simpa using w
  apply atOne two (t:=2)
  · apply root2 _ _ m s;rw [show (2:Int)^2=4 by decide,Int.mul_comm i];exact u
  apply root2 _ _ n t;rw [show (2:Int)^2=4 by decide,Int.mul_comm (i+j)];exact w

theorem modTwo (k : Small i j) (s : Branch 2 d e f)
    (g : Same2 d a) (h : Same2 e b) (v : Same2 f c) :
    Projective 2 d e f i j ↔ (pole2 a b c i j || scan at2 128 a b c i j)=true := by
  have ⟨_,l,m,n⟩ := s
  change ¬4∣d at l
  change ¬4∣e at m
  change ¬4∣f at n
  rw [Bool.or_eq_true,←binary k l m n g h v]
  rw [charts two s]
  constructor
  · exact fun m => m.imp (fun r => move2 g h v (forced2 r)) id
  rintro (r|r)
  · exact (charts two s).mp (poleTwo l m n (move2 (reverse2 g) (reverse2 h) (reverse2 v) r))
  exact .inr r

theorem modThree (k : Small i j) (s : Branch 3 d e f)
    (g : Same3 d a) (h : Same3 e b) (v : Same3 f c) :
    Projective 3 d e f i j ↔ (pole3 a b c || scan at3 9 a b c i j)=true := by
  have ⟨_,l,m,n⟩ := s
  change ¬9∣d at l
  change ¬9∣e at m
  change ¬9∣f at n
  rw [Bool.or_eq_true,←ternary k l m n g h v]
  unfold Same3 at g h v
  constructor
  · intro p
    rcases (charts three s).mp p with r|r
    · left
      have := forced3 r
      simp only [pole3,Bool.and_eq_true,beq_iff_eq] at this ⊢
      omega
    exact .inr r
  rintro (r|r)
  · simp only [pole3,Bool.and_eq_true,beq_iff_eq] at r
    have solve3 (x : Int) (u : ¬9∣x) (z : d%9=x%9) : AllPowers 3 x d := by
      apply good3 u _ (by omega)
      simp only [at3,if_pos (show x%3=0 by omega),Bool.or_eq_true,beq_iff_eq]
      omega
    apply atOne three (t:=0) <;> simp only [Int.zero_pow (by decide : 2≠0),
      Int.mul_zero,Int.add_zero] <;> apply solve3 <;> omega
  exact projectAffine three r
end Local05
