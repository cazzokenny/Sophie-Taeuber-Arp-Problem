import Plus.StepLawAdd
namespace Curve05
set_option maxHeartbeats 1400000
variable {A B m n : Rat} {P Q R U V : Node A B}

/-- The divided difference at Q. It holds also for a tangent. -/
theorem intercept (l : Chord P Q m) :
    2*m*Q.y=polar A B P.x Q.x-m^2*(P.x-Q.x) := by
  have a := l.deriv;have b := l.line
  rw [←a,show m^2*(P.x-Q.x)=m*(P.y-Q.y) by
    rw [show P.y-Q.y=m*(P.x-Q.x) by grind];grind]
  grind

theorem incidence (h : Join P Q U m) (k : Join Q R V n) :
    (n-m)*(Q.y+m*(R.x-Q.x)+R.y)=(R.x-P.x)*(R.x-U.x) := by
  have g := intercept h.chord
  have e := intercept k.chord.swap
  have s := k.chord.line
  have t := h.abscissa
  unfold polar at *
  rw [show Q.y+m*(R.x-Q.x)+R.y=2*Q.y+(m+n)*(R.x-Q.x) by grind,
    show (n-m)*(2*Q.y+(m+n)*(R.x-Q.x))=
      2*n*Q.y-2*m*Q.y+(n^2-m^2)*(R.x-Q.x) by grind,e,g,t]
  grind

theorem inlineCase (h : Join P Q U m) (k : Join Q R V m) (d : P.x≠R.x) : R=U.neg := by
  have a := incidence h k
  have t := (zeroProduct (show (R.x-P.x)*(R.x-U.x)=0 by grind)).resolve_left (by grind)
  have u := h.swap.ordinate
  have v := k.chord.line
  exact Node.equal (by show R.x=U.x;grind) (by show R.y= -U.y;grind)

theorem continueLine (h : Join P Q U m) (k : Join Q R V n)
    (d : n≠m) {q : Rat} (e : (n-m)*q=R.x-P.x) :
    (q-m)*(R.x-U.x)=R.y-U.y := by
  have f := incidence h k
  have t : Q.y+m*(R.x-Q.x)+R.y=q*(R.x-U.x) := by
    apply timesEq (show n-m≠0 by grind)
    rw [Rat.mul_comm _ (n-m),f,←e];grind
  have u := h.swap.ordinate
  grind

theorem collision (h : Join P Q U m) (k : Join Q R V n)
    (d : n≠m) {q : Rat} (e : (n-m)*q=R.x-P.x) (r : U.x=R.x) :
    (q-m)*(U.y+R.y)=polar A B U.x R.x := by
  have l := continueLine h k d e
  have sy : R.y=U.y := by grind
  have b := h.swap.ordinate
  have c := k.chord.line
  have t : 2*R.y=(n-m)*(R.x-Q.x) := by grind
  have w : q*(2*R.y)=(R.x-P.x)*(R.x-Q.x) := by rw [t,←e];grind
  have u := h.chord.complete h.abscissa (v:= -U.y) (by have := h.ordinate;grind)
  have j := h.ordinate
  have f : polar A B U.x R.x= -2*m*R.y+(R.x-P.x)*(R.x-Q.x) := by
    have a := h.abscissa
    have v : polar A B U.x U.x - polar A B P.x U.x =
        (U.x-P.x)*(m^2+U.x-Q.x) := by unfold polar;grind
    have g : m*(P.y- -U.y)= -m^2*(U.x-P.x) := by
      rw [show P.y- -U.y= -(m*(U.x-P.x)) by grind];grind
    rw [←r,sy]
    grind
  grind
end Curve05
