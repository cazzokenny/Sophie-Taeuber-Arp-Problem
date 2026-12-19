import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [-121, 1584, -4821, -396, 12393, -6480, -3807, 972]
private theorem avoid0 : Five.Avoid P0 5 := by decide +kernel

theorem dropY100s3213 {h u v : Rat}
    (e0 : -3*h^2+3*u^2+6*u-6=0)
    (e1 : -6*h*v+6*v^2+6*v-4=0)
    (e2 : 6*h^2-6*h*u+6*h-3*v^2-2=0)
    : False := by
  have g0 : 144*h^3-36*h^2*v^2+12*h^2-72*h*v^2-48*h+9*v^4+12*v^2+4=0 := by
    apply combine e0 e2 1
      (12*h^2)
      (6*h^2+6*h*u+18*h-3*v^2-2) (by decide)
    grind
  have g2 : -972*h^7+3807*h^6+6480*h^5-12393*h^4+396*h^3+4821*h^2-1584*h+121=0 := by
    apply combine g0 e1 8
      (-54*h^4+54*h^3*v+216*h^3+126*h^2*v+360*h^2-246*h*v-528*h+66*v+110)
      (324*h^5*v+1296*h^5+972*h^4*v+4212*h^4-81*h^3*v^3-432*h^3*v^2+324*h^3*v-2520*h^3-189*h^2*v^3+18*h^2*v^2-2628*h^2*v-2616*h^2+369*h*v^3+324*h*v^2+1140*h*v+1320*h-99*v^3-66*v^2-132*v-132) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 h) (-1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
