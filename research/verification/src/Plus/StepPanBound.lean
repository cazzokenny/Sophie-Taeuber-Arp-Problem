import Plus.StepPanFrame
import Plus.GridTangent
open Poly Junction Peel Few HalfNet Mixed
namespace Pan04
set_option maxHeartbeats 5000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

def model (b c d e : Int) : Six Rat := ⟨0,0,b,(b:Rat)+c,(d:Rat)+c,(e:Rat)+d-b⟩
def size (b c d e f : Int) : Int := b*c+d*(b+c)+e*(d+c)+f*(e+d-b)

theorem tangent (p0 : Tile s p) (a b c d e f t : Int)
    (can : 0≤a ∧ 0≤b ∧ 0≤c ∧ 0≤d ∧ 0≤e ∧ 0≤f ∧ a+b=d+e ∧ b+c=e+f)
    (pos : 0<size b c d e f)
    (lo : 10*t^2≤6000000000000*size b c d e f) :
    t*s ≤ 1000000*(a*p.b + b*p.f + c*p.d - d*p.a - e*p.e - f*p.c) := by
  have ca : (a:Rat)+b=(d:Rat)+e := by
    simp only [←Rat.intCast_add,Rat.intCast_inj];omega
  have cb : (b:Rat)+c=(e:Rat)+f := by
    simp only [←Rat.intCast_add,Rat.intCast_inj];omega
  have cs : C (model b c d e) = ⟨a,b,c,d,e,f⟩ := by
    simp only [model,C,Six.mk.injEq];grind
  have cs2 : sides (C (model b c d e)) := by
    rw [cs];simp only [Mixed.sides,Rat.intCast_nonneg];omega
  have ar : area (model b c d e)=(size b c d e f:Rat) := by
    unfold area form;rw [cs]
    simp only [model,dot,size,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul];grind
  have t1 := Rat.intCast_le_intCast.mpr lo
  have t2 := congrArg (fun n : Int => (n:Rat)) p0.area
  have t3 : 0<(s:Rat) := Rat.intCast_pos.mpr p0.pos
  have t4 := Rat.mul_pos t3 t3
  simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat] at t1 t2
  have a0 : 0<area (model b c d e) := by rw [ar];exact Rat.intCast_pos.mpr pos
  have a1 : 0<area (support p) := by rw [areaEq];grind
  have j : ((t:Rat)*s)^2≤(1000000:Rat)^2*area (model b c d e)*area (support p) := by
    have z := Rat.mul_le_mul_of_nonneg_right t1 (Rat.le_of_lt t4)
    have y := congrArg (fun v : Rat => v * size b c d e f) t2;dsimp only at y
    rw [ar,areaEq];grind
  have k := Screen.tangent cs2 (lengths p0.ok) (b:=support p)
    (by unfold below;grind) a0 a1 (by decide) j
  apply Rat.intCast_le_intCast.mp
  rw [cs] at k
  simp only [dot,support,Rat.intCast_mul,Rat.intCast_add,Rat.intCast_sub,
    Rat.intCast_ofNat] at k ⊢
  grind

end Pan04
