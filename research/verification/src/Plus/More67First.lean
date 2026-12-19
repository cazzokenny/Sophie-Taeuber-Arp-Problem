import Plus.More67Chord
namespace More67.Scale
open Poly Narrow
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {d : Row} {k U S A B C a b c u v w g h : Nat}

/-- The residual integer search of Study 15, Sections 6 and 7. The parameter
K is fixed at its largest value to make one test applicable to all rows. -/
structure Search (U a b c u v w A B C g h : Nat) : Prop where
  range : 35450885≤U ∧ U≤6000000000000
  part : Parts U a b c u v w
  factors : a=A*u^2 ∧ b=B*v^2 ∧ c=C*w^2
  positive : 0<A ∧ 0<B ∧ 0<C
  limits : a≤2*U ∧ b≤2*U
  gap : a=b+c ∨ b=a+c
  small : prime*c<48*1692338*U
  prim : U.Coprime (Nat.gcd a b)
  weights : 1≤h ∧ h<g ∧ g<1692338
  depth : 2*g*U≤1692338*a
  equation : 96*(g*b)=96*(h*a)+prime*(A*B*C)
  third : 1≤w ∧ w≤2015 ∧ 1477120*C*w^2<U
  coeff : A*B≤4*w^2
  size : prime*(A*B*C)<192*1692338*6000000000000

def Residual : Prop := ∃U a b c u v w A B C g h, Search U a b c u v w A B C g h

theorem thirdBound (z : 0<c) (e : c=C*w^2) (h : prime*c<48*1692338*U)
    (x : U≤6000000000000) :
    1≤w ∧ w≤2015 ∧ 1477120*C*w^2<U := by
  have t : 1477120*c<U := by unfold prime at h;omega
  have p : 0<C := Nat.pos_of_dvd_of_pos (show C∣c from ⟨_,e⟩) z
  have f : w^2∣c := by rw [e];exact Nat.dvd_mul_left _ _
  have g := Nat.le_of_dvd z f
  have u : 1≤w := by
    cases w with
    | zero => simp at e;omega
    | succ _ => omega
  have l : w≤2015 := by
    by_cases a : 2016≤w
    · have := Nat.pow_le_pow_left a 2;omega
    omega
  exact ⟨u,l,by rw [Nat.mul_assoc,←e];exact t⟩

theorem coeffBound (m : 0<U) (t : U=u*v*w) (x : a=A*u^2) (y : b=B*v^2)
    (l : a≤2*U) (r : b≤2*U) : A*B≤4*w^2 := by
  have z : 0<u*v := Nat.pos_of_dvd_of_pos (show u*v∣U from ⟨w,t⟩) m
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos z (n:=2))
  rw [show (u*v)^2*(A*B)=a*b by rw [x,y];grind,
    show (u*v)^2*(4*w^2)=2*U*(2*U) by rw [t];grind]
  exact Nat.mul_le_mul l r

theorem reduced (m : 0<U) (t : U=u*v*w)
    (x : a=A*u^2) (y : b=B*v^2) (z : c=C*w^2)
    (e : 96*U^2*(g*b)=96*U^2*(h*a)+prime*(a*b*c)) :
    96*(g*b)=96*(h*a)+prime*(A*B*C) := by
  have r : a*b*c=U^2*(A*B*C) := by rw [t,x,y,z];grind
  rw [r] at e
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos m (n:=2))
  rw [Nat.mul_add (U^2) (96*(h*a)),show U^2*(96*(g*b))=96*U^2*(g*b) by ac_rfl,e]
  congr 1 <;> ac_rfl

theorem Chord.search (p : Chord k U a b c g h) (cap : k≤1692338)
    (small : U≤6000000000000) :
    ∃u v w A B C, Search U a b c u v w A B C g h := by
  have x := p.parts
  obtain ⟨A,da⟩ := x.da
  obtain ⟨B,db⟩ := x.db
  obtain ⟨C,dc⟩ := x.dc
  rw [Nat.mul_comm _ A] at da
  rw [Nat.mul_comm _ B] at db
  rw [Nat.mul_comm _ C] at dc
  have e := reduced p.up x.total da db dc p.eq
  have t := Nat.lt_of_lt_of_le p.small (Nat.mul_le_mul_right U (Nat.mul_le_mul_left 48 cap))
  have up := Nat.lt_of_lt_of_le p.weights.2.2 cap
  refine ⟨_,_,_,A,B,C,⟨p.lower cap,small⟩,x,⟨da,db,dc⟩,
    ⟨Nat.pos_of_dvd_of_pos ⟨_,da⟩ p.ap,Nat.pos_of_dvd_of_pos ⟨_,db⟩ p.bp,
    Nat.pos_of_dvd_of_pos ⟨_,dc⟩ p.cp⟩,⟨p.al,p.bl⟩,p.gap,t,p.prim,
    ⟨p.weights.1,p.weights.2.1,up⟩,Nat.le_trans p.depth (Nat.mul_le_mul_right a cap),e,
    thirdBound p.cp dc t small,coeffBound p.up x.total da db p.al p.bl,?_⟩
  have bl := Nat.le_trans p.bl (Nat.mul_le_mul_left 2 small)
  have b1 := Nat.mul_lt_mul_of_pos_right up p.bp
  have b2 := Nat.mul_le_mul_left 1692338 bl
  omega

/-- The two denominator divisibilities before taking their gcd. -/
structure Common (k S U : Nat) : Prop where
  scale : U∣k*S
  factor : U∣k*fac (k-1)

theorem Common.divides (x : Common k S U) : U∣budget k S := by
  have t := Nat.dvd_gcd x.scale x.factor
  rw [Nat.gcd_mul_left] at t;exact t

/-- Remaining branch after the original trapezoid has been left. -/
def First (k S : Nat) : Prop :=
  ∃U, Common k S U ∧ ((∃B C i j m W, Y k U B C i j m W) ∨
    (∃a b c g h, Chord k U a b c g h))

theorem reduction (r : d∈rows) (s : 0<S) (e : First d.k.toNat S) :
    Restriction d.k.toNat S ∨ Residual := by
  obtain ⟨U,x,y|b⟩ := e
  · obtain ⟨_,_,_,_,_,_,w⟩ := y
    exact .inl (firstY r s x.divides w).2
  obtain ⟨a,b,c,g,h,p⟩ := b
  by_cases small : U≤6000000000000
  · obtain ⟨u,v,w,A,B,C,j⟩ := p.search (rowLimits r).2 small
    exact .inr ⟨U,a,b,c,u,v,w,A,B,C,g,h,j⟩
  have l : 6000000000000<U := by omega
  exact .inl (conclude r s x.divides l (p.spread l))

theorem scaleBound (r : d∈rows) (s : 0<S) (e : First d.k.toNat S)
    (finite : ¬Residual) :
    threshold ≤ side d.k.toNat S ∧ 6000000000000 < budget d.k.toNat S ∧
    Spread (budget d.k.toNat S) ∧ TwoPrimes d.k.toNat S ∧
    (∀q n, IsPrime q → ¬S∣q^n) := by
  obtain ⟨a,b,c,f⟩ := (reduction r s e).resolve_right finite
  exact ⟨c,a,b,f,fun _ _ p => noPrimePower f p⟩
end More67.Scale
