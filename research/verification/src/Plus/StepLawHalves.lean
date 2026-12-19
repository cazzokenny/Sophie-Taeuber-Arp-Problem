import Plus.StepLawMinimum
namespace Curve05
set_option maxHeartbeats 1700000
variable {A B x y z : Rat}

structure Radicals (A B x y z : Rat) : Prop where
  mid : y^2=x^2+A
  high : z^2=x^2+B

def lift (x y z : Rat) := (x+y)*(x+z)
def height (x y z : Rat) := (x+y)*(x+z)*(y+z)

namespace Radicals
theorem advance (g : Radicals A B x y z) : lift x y z+A=(x+y)*(y+z) ∧
    lift x y z+B=(x+z)*(y+z) := by
  obtain ⟨a,b⟩ := g
  unfold lift
  constructor <;> grind

theorem nonzero (g : Radicals A B x y z) (s : Smooth A B) : height x y z≠0 := by
  obtain ⟨a,b⟩ := g
  obtain ⟨u,v,w⟩ := s
  apply prodNZ
  · exact prodNZ (fun h => by rw [show y= -x by grind] at a;grind)
      (fun h => by rw [show z= -x by grind] at b;grind)
  intro h
  rw [show z= -y by grind] at b
  grind

theorem eqn (g : Radicals A B x y z) : On A B (lift x y z) (height x y z) := by
  unfold On
  rw [g.advance.1,g.advance.2]
  unfold height lift;grind

def half (g : Radicals A B x y z) : Node A B := ⟨_,_,g.eqn⟩

theorem halfX (g : Radicals A B x y z) (s : Smooth A B) :
    xread (dbl g.half.pt)=x^2 := by
  rw [dblX s]
  change twice A B (lift x y z)=(x:Rat)^2
  rw [(double g.eqn (g.nonzero s)).2]
  have n := g.nonzero s
  have t : lift x y z ^2-A*B=x*(2*height x y z) := by
    have a := g.mid;have b := g.high
    rw [show A=y^2-x^2 by grind,show B=z^2-x^2 by grind]
    unfold lift height;grind
  unfold roots
  apply congrArg (fun a : Rat => a^2)
  apply timesEq (show 2*height x y z≠0 by grind)
  rw [Rat.div_mul_cancel (by grind),t]

theorem finite (g : Radicals A B x y z) (s : Smooth A B) :
    ∃ R : Node A B, dbl g.half.pt=R.pt ∧ R.x=x^2 := by
  rcases joinCases s g.half g.half with ⟨e,_⟩|⟨R,_,_,d⟩
  · have v : height x y z= -height x y z := congrArg Node.y e
    have := g.nonzero s
    grind
  have t := g.halfX s
  unfold dbl at t
  rw [d] at t
  exact ⟨R,d,t⟩
end Radicals
end Curve05
