import Plus.SmallResultant
open Poly Junction Peel
namespace Few
set_option maxHeartbeats 1800000
/-- Both possible exits of the upper ray. No resultant or root hypothesis.
    The other nonhorizontal direction is obtained by reflection. -/
theorem doubleVertical {a b c : Rat} (p : 0<a)
    (low : 4*a*(2*c+a)=3) (right : 4*(2*b*(2-c)-b^2-a^2)=3)
    (top : 8*(1-b)*(2-c-b)=3 ∨ 4*(3-4*b+b^2-c^2)=3) : False := by
  have f : sidePoly a b := by
    have d := congrArg (fun x : Rat => b*x) low
    have t := congrArg (fun x : Rat => a*x) right
    dsimp only at d t;unfold sidePoly;grind
  rcases top with h|h
  · apply firstTop p f
    have d := congrArg (fun x : Rat => (1-b)*x) low
    have t := congrArg (fun x : Rat => a*x) h
    dsimp only at d t;grind
  apply nextTop p f
  have d : 64*a^2*c^2=(3-4*a^2)^2 := by
    rw [show 3-4*a^2=8*a*c by grind];grind
  have t := congrArg (fun x : Rat => 16*a^2*x) h
  dsimp only at t;grind
#print axioms doubleVertical
end Few
