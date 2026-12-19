import Plus.StepLawBasic
namespace Curve05
set_option maxHeartbeats 1300000
variable {A B m n : Rat} {P Q : Node A B}

structure Chord (P Q : Node A B) (m : Rat) : Prop where
  line : m*(Q.x-P.x)=Q.y-P.y
  deriv : m*(P.y+Q.y)=polar A B P.x Q.x

theorem polynomial (A B a b : Rat) :
    (b-a)*polar A B a b=b*(b+A)*(b+B)-a*(a+A)*(a+B) := by
  unfold polar;grind

theorem regularSecant (h : P.x≠Q.x) (l : m*(Q.x-P.x)=Q.y-P.y) : Chord P Q m := by
  refine ⟨l,timesEq (show Q.x-P.x≠0 by grind) ?_⟩
  have e := polynomial A B P.x Q.x
  have a := P.onCurve;have b := Q.onCurve
  unfold On at a b
  rw [←a,←b] at e
  rw [show m*(P.y+Q.y)*(Q.x-P.x)=(m*(Q.x-P.x))*(P.y+Q.y) by grind,l]
  grind

namespace Chord
theorem swap (l : Chord P Q m) : Chord Q P m := by
  obtain ⟨a,b⟩ := l
  unfold polar at b
  exact ⟨by grind,by unfold polar;grind⟩

theorem reflect (l : Chord P Q m) : Chord P.neg Q.neg (-m) := by
  obtain ⟨a,b⟩ := l
  constructor <;> simp only [Node.neg] <;> grind

theorem allowed (l : Chord P Q m) (s : Smooth A B) : Q≠P.neg := by
  rintro rfl
  obtain ⟨a,b⟩ := l
  simp only [Node.neg] at a b
  have n : P.y=0 := by grind
  have h := P.onCurve
  rw [n] at h
  have := s.regular h
  grind

theorem unique (l : Chord P Q m) (s : Smooth A B) (r : Chord P Q n) : m=n := by
  by_cases e : P.x=Q.x
  · have h := (Node.alternatives e).resolve_right (l.allowed s)
    subst Q
    have p : P.y≠0 := fun d => l.allowed s (Node.equal rfl (by show P.y= -P.y;grind))
    exact timesEq (show P.y+P.y≠0 by grind) (l.deriv.trans r.deriv.symm)
  exact timesEq (show Q.x-P.x≠0 by grind) (l.line.trans r.line.symm)

theorem complete (l : Chord P Q m) {u v : Rat}
    (t : u=m^2-A-B-P.x-Q.x) (z : v=P.y+m*(u-P.x)) :
    m*(P.y+v)=polar A B P.x u := by
  have a := l.line;have b := l.deriv
  have q : polar A B P.x u-polar A B P.x Q.x=(u-Q.x)*m^2 := by
    unfold polar;grind
  rw [show m*(P.y+v)=m*(P.y+Q.y)+(u-Q.x)*m^2 by
    rw [show v=Q.y+m*(u-Q.x) by grind];grind,b]
  grind

theorem third (l : Chord P Q m) {u v : Rat}
    (t : u=m^2-A-B-P.x-Q.x) (z : v=P.y+m*(u-P.x)) : On A B u (-v) := by
  have k := l.complete t z
  have a := P.onCurve
  unfold On at a ⊢
  have h := polynomial A B P.x u
  rw [←a,←k,show (u-P.x)*(m*(P.y+v))=(m*(u-P.x))*(P.y+v) by grind,
    show m*(u-P.x)=v-P.y by grind] at h
  grind
end Chord
end Curve05
