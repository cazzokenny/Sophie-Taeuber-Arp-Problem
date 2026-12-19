import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [-16, 576, -5952, 11232, 73656, -60912, -79056, -5832, 5103]
private theorem avoid0 : Five.Avoid P0 5 := by decide +kernel

theorem dropY101s3213 {h u v : Rat}
    (e0 : -3*h^2+3*u^2+6*u-6=0)
    (e1 : -3*h^2+3*v^2+6*v-4=0)
    (e2 : 9*h^2-6*h*u-6*h*v+6*h-2=0)
    : False := by
  have g0 : 45*h^4-108*h^3*v+216*h^3+36*h^2*v^2-144*h^2*v+24*h*v-48*h+4=0 := by
    apply combine e0 e2 1
      (12*h^2)
      (9*h^2+6*h*u-6*h*v+18*h-2) (by decide)
    grind
  have g2 : -5103*h^8+5832*h^7+79056*h^6+60912*h^5-73656*h^4-11232*h^3+5952*h^2-576*h+16=0 := by
    apply combine g0 e1 1
      (81*h^4+108*h^3*v+432*h^3+216*h^2*v+480*h^2-24*h*v-96*h+4)
      (2916*h^6-1296*h^5*v+10368*h^5-2592*h^4*v+8064*h^4+288*h^3*v-2304*h^3+144*h^2) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 h) (-1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
