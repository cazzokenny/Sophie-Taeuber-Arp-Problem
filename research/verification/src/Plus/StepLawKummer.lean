import Plus.StepLawCoset
namespace Curve05
set_option maxHeartbeats 1500000
variable {A B m t r : Rat} {P Q R : Node A B}

theorem subtractLine (h : Join P Q R m) (t : Rat) :
    polar A B P.x t-m*(2*P.y+m*(t-P.x))=(t-Q.x)*(t-R.x) := by
  have a := intercept h.chord.swap
  have u := h.abscissa
  have v : polar A B P.x t-polar A B Q.x P.x=(t-Q.x)*(P.x+Q.x+t+(A+B)) := by
    unfold polar;grind
  have e : m*(2*P.y+m*(t-P.x))=2*m*P.y+m^2*(t-P.x) := by grind
  rw [e,a,u];grind

theorem evaluateLine (h : Join P Q R m) (t : Rat) :
    t*(t+A)*(t+B)-(P.y+m*(t-P.x))^2=(t-P.x)*(t-Q.x)*(t-R.x) := by
  have a := P.onCurve
  unfold On at a
  have b := polynomial A B P.x t
  rw [←a] at b
  rw [Rat.mul_assoc (t-P.x),←subtractLine h]
  grind

theorem squareAt (h : Join P Q R m) (e : (-r)*(-r+A)*(-r+B)=0) :
    (P.x+r)*(Q.x+r)*(R.x+r)=(P.y+m*(-r-P.x))^2 := by
  have d := evaluateLine h (-r)
  rw [e] at d;grind

def Paired (x y : Rat) := ∃ a : Rat, a≠0 ∧ x*y=a^2
def Square (x : Rat) := ∃ a : Rat, x=a^2

theorem shareAt (h : Join P Q R m) (e : (-r)*(-r+A)*(-r+B)=0)
    (u : Paired (P.x+r) (Q.x+r)) : Square (R.x+r) := by
  obtain ⟨a,n,p⟩ := u
  have g := squareAt h e
  rw [p] at g
  let z := P.y+m*(-r-P.x)
  refine ⟨z/a,timesEq (show a^2≠0 by have := prodNZ n n;grind) ?_⟩
  rw [show (z/a)^2*a^2=(z/a*a)^2 by grind,Rat.div_mul_cancel n,Rat.mul_comm]
  exact g

theorem halves (s : Smooth A B) (a : Square P.x) (b : Square (P.x+A))
    (c : Square (P.x+B)) : ∃ D, P.pt=dbl D := by
  obtain ⟨x,h⟩ := a;obtain ⟨y,k⟩ := b;obtain ⟨z,l⟩ := c
  have f : Radicals A B x y z := ⟨by grind,by grind⟩
  obtain ⟨R,t,e⟩ := f.finite s
  rcases Node.alternatives (P:=R) (Q:=P) (e.trans h.symm) with rfl|rfl
  · exact ⟨_,t.symm⟩
  exact ⟨opp f.half.pt,by rw [dblOpp s,t];rfl⟩

structure Match (P Q : Node A B) : Prop where
  a : Paired P.x Q.x
  b : Paired (P.x+A) (Q.x+A)
  c : Paired (P.x+B) (Q.x+B)

theorem Match.related (s : Smooth A B) (h : Match P Q) : Related P.pt Q.pt := by
  apply Related.viaSum s
  rcases joinCases s P Q with ⟨_,z⟩|⟨R,m,g,u⟩
  · exact ⟨.infinity,z⟩
  rw [u]
  apply halves s
  · have a := shareAt g (r:=0) (by grind) (by simpa only [Rat.add_zero] using h.a)
    simpa only [Rat.add_zero] using a
  · exact shareAt g (by grind) h.b
  exact shareAt g (by grind) h.c
end Curve05
