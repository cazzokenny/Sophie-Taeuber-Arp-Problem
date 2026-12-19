import Plus.HermitianTrace
open Std Lean.Grind
namespace Shape24
set_option maxHeartbeats 2500000
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
attribute [local instance] Semiring.natCast Ring.intCast
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
variable {h k l : H K} {a b c d e f : K}

/-- Squared Euclidean distance in the triangular coordinate frame. -/
def metric (x y : K) := x^2+x*y+y^2
def Isom (a b c d : K) := ∀ x y, metric (a*x+c*y) (b*x+d*y)=metric x y
def Match (h k : H K) (a b c d : K) := Isom a b c d ∧ ∃ e f,
  ∀ x y, region h x y ↔ region k (a*x+c*y+e) (b*x+d*y+f)
def Rigid (h k : H K) := ∃ a b c d, Match h k a b c d

theorem gram (m : Isom a b c d) : a^2+a*b+b^2=1 ∧ c^2+c*d+d^2=1 ∧
    2*a*c+a*d+b*c+2*b*d=1 := by
  have := m 1 0;have := m 0 1;have := m 1 1
  unfold metric at *;grind
theorem squareOne (p : a^2=1) : a=1 ∨ a= -1 := by
  have := Field.of_mul_eq_zero (show (a-1)*(a+1)=0 by grind);grind
theorem invert (m : Isom a b c d) : a*d-b*c≠0 := by
  obtain ⟨i,j,q⟩ := gram m
  have r := congrArg (fun z : K => z^2) q
  have t := congrArg (fun z : K => z*(c^2+c*d+d^2)) i
  dsimp only at r t
  have s : (a*d-b*c)^2=1 := by grind
  intro h;rw [h] at s;grind

theorem Match.trans {i j u v : K} (p : Match h k a b c d) (q : Match k l i j u v) :
    Match h l (i*a+u*b) (j*a+v*b) (i*c+u*d) (j*c+v*d) := by
  obtain ⟨m,e,f,s⟩ := p;obtain ⟨n,r,t,w⟩ := q
  constructor
  · intro x y
    rw [show (i*a+u*b)*x+(i*c+u*d)*y=i*(a*x+c*y)+u*(b*x+d*y) by grind,
        show (j*a+v*b)*x+(j*c+v*d)*y=j*(a*x+c*y)+v*(b*x+d*y) by grind,n,m]
  refine ⟨i*e+u*f+r,j*e+v*f+t,?_⟩
  intro x y
  rw [s,w,show i*(a*x+c*y+e)+u*(b*x+d*y+f)+r=(i*a+u*b)*x+(i*c+u*d)*y+(i*e+u*f+r) by grind,
    show j*(a*x+c*y+e)+v*(b*x+d*y+f)+t=(j*a+v*b)*x+(j*c+v*d)*y+(j*e+v*f+t) by grind]
theorem Rigid.trans (p : Rigid h k) (q : Rigid k l) : Rigid h l := by
  obtain ⟨_,_,_,_,m⟩ := p;obtain ⟨_,_,_,_,n⟩ := q
  exact ⟨_,_,_,_,m.trans n⟩

theorem Rigid.symm (p : Rigid h k) : Rigid k h := by
  obtain ⟨a,b,c,d,m,e,f,q⟩ := p
  let z := (a*d-b*c)⁻¹
  have g : (a*d-b*c)*z=1 := Field.mul_inv_cancel (invert m)
  have r (x y : K) :
      a*(d*z*x+ -c*z*y)+c*(-b*z*x+a*z*y)=x ∧
      b*(d*z*x+ -c*z*y)+d*(-b*z*x+a*z*y)=y := by
    have := congrArg (fun k : K => k*x) g
    have := congrArg (fun k : K => k*y) g
    dsimp only at *;grind
  refine ⟨d*z,-b*z,-c*z,a*z,?_,c*z*f-d*z*e,b*z*e-a*z*f,?_⟩
  · intro x y
    have := m (d*z*x+ -c*z*y) (-b*z*x+a*z*y)
    rw [(r x y).1,(r x y).2] at this;exact this.symm
  intro x y
  have w := r (x-e) (y-f)
  rw [q,show a*(d*z*x+ -c*z*y+(c*z*f-d*z*e))+c*(-b*z*x+a*z*y+(b*z*e-a*z*f))+e=x by grind,
     show b*(d*z*x+ -c*z*y+(c*z*f-d*z*e))+d*(-b*z*x+a*z*y+(b*z*e-a*z*f))+f=y by grind]

theorem stMap (h : H K) : Match h h.swap 0 1 1 0 := by
  refine ⟨by intro x y;unfold metric;grind,0,0,?_⟩
  intro x y;have := (generators h x y).1;grind
theorem halfMap (h : H K) : Match h h.conj (-1) 0 0 (-1) := by
  refine ⟨by intro x y;unfold metric;grind,h.s,h.t,?_⟩
  intro x y;have := (generators h x y).2.1;grind
theorem trMap (h : H K) : Match h h.third 1 (-1) 0 (-1) := by
  refine ⟨by intro x y;unfold metric;grind,0,h.s+h.t-h.u+h.v,?_⟩
  intro x y;have := (generators h x y).2.2;grind

theorem Cong.rigid (p : Cong h k) : Rigid h k := by
  induction p with
  | refl h => exact ⟨1,0,0,1,by intro x y;unfold metric;grind,0,0,by intro x y;grind⟩
  | st h => exact ⟨_,_,_,_,stMap h⟩
  | tr h => exact ⟨_,_,_,_,trMap h⟩
  | half h => exact ⟨_,_,_,_,halfMap h⟩
  | symm _ a => exact a.symm
  | trans _ _ a b => exact a.trans b
end Shape24
