import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [8, -47, 12]
private theorem avoid0 : Five.Avoid P0 7 := by decide +kernel

private def P1 : Five.Co := [-2, 0, 3]
private theorem avoid1 : Five.Avoid P1 7 := by decide +kernel

theorem dropY000s3222 {h u v : Rat}
    (e0 : -6*h*u+6*u^2+6*u-6=0)
    (e1 : -6*h*v+6*v^2+6*v-4=0)
    (e2 : 3*h^2+6*h-3*u^2-3*v^2-4=0)
    : False := by
  have g0 : 36*h^3-9*h^2*v^2+33*h^2-54*h*v^2-126*h+9*v^4+51*v^2+61=0 := by
    apply combine e0 e2 2
      (3*h^2+3*h*u+6*h-3*u-3*v^2-7)
      (6*h*u+24*h-6*u-6*v^2-20) (by decide)
    grind
  have g2 : 108*v^6-423*v^5-72*v^4+564*v^3-48*v^2-188*v+32=0 := by
    apply combine g0 e1 2
      (-6*v^3)
      (-36*h^2*v^2+9*h*v^4-36*h*v^3-69*h*v^2+24*h*v+9*v^5+27*v^4-111*v^3+105*v^2+70*v-16) (by decide)
    grind
  apply stop g2 (nz (Five.noRoot (by decide) avoid0 v) (nz (Five.noRoot (by decide) avoid1 v) (Five.noRoot (by decide) avoid1 v))) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0,P1]
  grind

end Branch69
