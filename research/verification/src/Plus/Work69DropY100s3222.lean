import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [-2, 0, 3]
private theorem avoid0 : Five.Avoid P0 7 := by decide +kernel

private def P1 : Five.Co := [-64, 280, -120, -366, 0, 27]
private theorem avoid1 : Five.Avoid P1 11 := by decide +kernel

theorem dropY100s3222 {h u v : Rat}
    (e0 : -3*h^2+3*u^2+6*u-6=0)
    (e1 : -6*h*v+6*v^2+6*v-4=0)
    (e2 : 6*h^2-6*h*u+6*h-3*v^2-4=0)
    : False := by
  have g0 : 144*h^3-36*h^2*v^2-12*h^2-72*h*v^2-96*h+9*v^4+24*v^2+16=0 := by
    apply combine e0 e2 1
      (12*h^2)
      (6*h^2+6*h*u+18*h-3*v^2-4) (by decide)
    grind
  have g2 : 81*v^7-1152*v^5-360*v^4+1572*v^3+48*v^2-560*v+128=0 := by
    apply combine g0 e1 1
      (-3*v^3)
      (-72*h^2*v^2+18*h*v^4-72*h*v^3-66*h*v^2+48*h*v+18*v^5-18*v^4-150*v^3+78*v^2+92*v-32) (by decide)
    grind
  apply stop g2 (nz (Five.noRoot (by decide) avoid0 v) (Five.noRoot (by decide) avoid1 v)) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0,P1]
  grind

end Branch69
