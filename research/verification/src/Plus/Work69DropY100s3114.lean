import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [16, -148, 264, 564, -936, -1116, 0, 81]
private theorem avoid0 : Five.Avoid P0 11 := by decide +kernel

theorem dropY100s3114 {h u v : Rat}
    (e0 : -3*h^2+3*u^2+6*u-6=0)
    (e1 : -6*h*v+6*v^2+6*v-2=0)
    (e2 : 6*h^2-6*h*u+6*h-3*v^2-2=0)
    : False := by
  have g0 : 144*h^3-36*h^2*v^2+12*h^2-72*h*v^2-48*h+9*v^4+12*v^2+4=0 := by
    apply combine e0 e2 1
      (12*h^2)
      (6*h^2+6*h*u+18*h-3*v^2-2) (by decide)
    grind
  have g2 : 81*v^7-1116*v^5-936*v^4+564*v^3+264*v^2-148*v+16=0 := by
    apply combine g0 e1 1
      (-3*v^3)
      (-72*h^2*v^2+18*h*v^4-72*h*v^3-78*h*v^2+24*h*v+18*v^5-18*v^4-156*v^3-6*v^2+50*v-8) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 v) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
