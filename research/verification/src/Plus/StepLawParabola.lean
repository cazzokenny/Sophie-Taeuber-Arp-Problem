import Plus.StepLawCross
namespace Curve05
set_option maxHeartbeats 1300000
variable {A B m n q : Rat} {P Q R U V : Node A B}

theorem continueChord (h : Join P Q U m) (k : Join Q R V n)
    (d : n≠m) (e : (n-m)*q=R.x-P.x) : Chord U R (q-m) := by
  have l := continueLine h k d e
  by_cases r : U.x=R.x
  · exact ⟨l,collision h k d e r⟩
  exact regularSecant r l

theorem lastX (h : Join P Q U m) (e : (n-m)*q=R.x-P.x) :
    hit U R (q-m)=Q.x+q*(q-m-n) := by
  unfold hit;rw [h.abscissa];grind

theorem agreeY (h : Join P Q U m) (k : Join Q R V n)
    (e : (n-m)*q=R.x-P.x) {w : Rat} (t : w=Q.x+q*(q-m-n)) :
    R.y+(q-m)*(w-R.x)=P.y+(q-n)*(w-P.x) := by
  have z := h.chord.line
  have f := k.chord.line
  have a : (n-m)*(w-Q.x)=(R.x-P.x)*(q-m-n) := by rw [t,←e];grind
  grind

theorem throughEnd {a : Rat} (l : Chord U R a) :
    (out U R a l).y= -(R.y+a*(hit U R a-R.x)) := by
  have := l.line
  simp only [out]
  grind

theorem commonHit (h : Join P Q U m) (k : Join Q R V n)
    (e : (n-m)*q=R.x-P.x) (l : Chord U R (q-m)) (r : Chord V P (q-n)) :
    out U R (q-m) l=out V P (q-n) r := by
  have a := lastX h e
  have b := lastX k.swap (q:=q) (R:=P) (n:=m) (by grind)
  have t : hit V P (q-n)=hit U R (q-m) := by rw [a,b];grind
  apply Node.equal
  · exact t.symm
  rw [throughEnd l,throughEnd r,t,agreeY h k e a]

theorem insideEq (s : Smooth A B) (h : Join P Q U m) (k : Join Q R V n) (e : P.x≠R.x) :
    plus U.pt R.pt=plus V.pt P.pt := by
  by_cases g : n=m
  · subst n
    rw [show plus U.pt R.pt=.infinity by
          rw [inlineCase h k e];exact vertical _]
    exact (show plus V.pt P.pt=.infinity by
      rw [inlineCase k.swap h.swap (Ne.symm e)];exact vertical _).symm
  let q := (R.x-P.x)/(n-m)
  have d : (n-m)*q=R.x-P.x := by
    rw [Rat.mul_comm];exact Rat.div_mul_cancel (by grind)
  have l := continueChord h k g d
  have r := continueChord k.swap h.swap (Ne.symm g) (q:=q) (by grind)
  rw [joinEq s (Join.make l),joinEq s (Join.make r),commonHit h k d l r]
end Curve05
