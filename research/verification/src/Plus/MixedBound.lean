import Plus.Mixed
open Std Lean.Grind
namespace Mixed
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {A B P Q R M : K} {p q b : Six K}
theorem scalar (a : 0≤A) (v : 0≤B) (e : R^2=A*B) :
    2*Q*P*R≤Q^2*A+P^2*B := by
  by_cases z : A=0
  · rw [z] at e ⊢
    have y : R=0 := by
      by_cases r : R=0
      · exact r
      have := OrderedRing.sq_pos r;grind
    have := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=P)) v
    rw [y];grind
  have f := OrderedRing.sq_nonneg (a:=Q*A-P*R)
  have w := congrArg (fun x => P^2*x) e;dsimp only at w
  by_cases g : 2*Q*P*R≤Q^2*A+P^2*B
  · exact g
  have := OrderedRing.mul_lt_mul_of_pos_left
    (show Q^2*A+P^2*B<2*Q*P*R by grind) (show 0<A by grind)
  grind

theorem mixed (l : sides (C p)) (r : sides (C q)) (u : 0≤area p)
    (v : 0<area q) (h : below q b) (e : R^2=area p*area q) :
    R≤dot (C p) b := by
  have w := perimeter r v
  have a := sumC p
  have n : 0≤sum p := by rw [←a];unfold sum;unfold sides at l;grind
  by_cases t : sum p=0
  · have k := nonneg p;rw [t] at k
    have z : R=0 := by
      by_cases g : R=0
      · exact g
      have := OrderedRing.sq_pos g
      rw [show area p=0 by grind] at e;grind
    rw [z]
    rw [t] at a
    have g : (C p).a=0 ∧ (C p).b=0 ∧ (C p).c=0 ∧ (C p).d=0 ∧ (C p).e=0 ∧ (C p).f=0 := by
      unfold sum at a;unfold sides at l;grind
    obtain ⟨g1,g2,g3,g4,g5,g6⟩ := g;unfold dot;rw [g1,g2,g3,g4,g5,g6];grind
  have s := scalar (P:=sum p) (Q:=sum q) u (show 0≤area q by grind) e
  have j := key p q
  have m : form p q≤dot (C p) b := monotone l h
  have g := OrderedRing.mul_pos w (show 0<sum p by grind)
  by_cases i : R≤dot (C p) b
  · exact i
  have f := OrderedRing.mul_lt_mul_of_pos_left (show form p q<R by grind) g
  grind

theorem equality (l : sides (C p)) (r : sides (C q)) (u : 0<area p)
    (v : 0<area q) (h : below q b) (e : R^2=area p*area q)
    (a : dot (C p) b=R) : kernel (minus (sum q) (sum p) p q) := by
  have m : form p q≤R := by rw [←a];exact monotone l h
  have g := OrderedRing.mul_pos (perimeter r v) (perimeter l u)
  have z := OrderedRing.mul_le_mul_of_nonneg_left m (show 0≤sum q*sum p by grind)
  have s := scalar (P:=sum p) (Q:=sum q) (show 0≤area p by grind) (show 0≤area q by grind) e
  have j := key p q
  exact zeroCase (by rw [sumMinus];grind) (by rw [polarized];grind)

def related (p q : Six K) (c : K) :=
  ∃ x y : K, p.a=c*q.a+x ∧ p.b=c*q.b+(x+y) ∧ p.c=c*q.c+y ∧
     p.d=c*q.d-x ∧ p.e=c*q.e-(x+y) ∧ p.f=c*q.f-y

theorem relatedOf {a b c : K} (g : kernel (minus b a p q)) (r : b*c=a) (v : 0<b) :
    related p q c := by
  refine ⟨p.a-c*q.a,p.c-c*q.c,?_⟩
  simp only [kernel,minus] at g
  rw [←r] at g
  have aux {x y : K} (t : b*x=b*y) : x=y := by
    by_cases h : x<y
    · have := OrderedRing.mul_lt_mul_of_pos_left h v;grind
    by_cases h1 : y<x
    · have := OrderedRing.mul_lt_mul_of_pos_left h1 v;grind
    grind
  refine ⟨by grind,aux ?_,by grind,aux ?_,aux ?_,aux ?_⟩ <;> clear aux <;> grind

theorem homothety (l : sides (C p)) (r : sides (C q)) (u : 0<area p)
    (v : 0<area q) (h : below q b) (e : R^2=area p*area q)
    (a : dot (C p) b=R) : ∃ c : K, 0<c ∧ related p q c := by
  have g := equality l r u v h e a
  have w := perimeter r v
  have y := perimeter l u
  let c := sum p*(sum q)⁻¹
  have e1 : sum q*c=sum p := by
    have := Field.mul_inv_cancel (show sum q≠0 by grind)
    unfold c;grind
  refine ⟨c,?_,relatedOf g e1 w⟩
  by_cases k : 0<c
  · exact k
  have := OrderedRing.mul_le_mul_of_nonneg_left (show c≤0 by grind) (show 0≤sum q by grind)
  grind
#print axioms mixed
#print axioms homothety
end Mixed
