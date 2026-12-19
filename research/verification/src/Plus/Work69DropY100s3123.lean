import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [16, -140, 168, 696, -648, -1080, 0, 81]
private theorem avoid0 : Five.Avoid P0 5 := by decide +kernel

theorem dropY100s3123 {h u v : Rat}
    (e0 : -3*h^2+3*u^2+6*u-6=0)
    (e1 : -6*h*v+6*v^2+6*v-2=0)
    (e2 : 6*h^2-6*h*u+6*h-3*v^2-4=0)
    : False := by
  have g0 : 144*h^3-36*h^2*v^2-12*h^2-72*h*v^2-96*h+9*v^4+24*v^2+16=0 := by
    apply combine e0 e2 1
      (12*h^2)
      (6*h^2+6*h*u+18*h-3*v^2-4) (by decide)
    grind
  have g2 : 81*v^7-1080*v^5-648*v^4+696*v^3+168*v^2-140*v+16=0 := by
    apply combine g0 e1 1
      (-3*v^3)
      (-72*h^2*v^2+18*h*v^4-72*h*v^3-66*h*v^2+24*h*v+18*v^5-18*v^4-144*v^3+30*v^2+46*v-8) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 v) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
