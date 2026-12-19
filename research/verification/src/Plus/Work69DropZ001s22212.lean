import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [2304, -89088, 1340404, -9836832, 35969127, -59348304, 32817645, 16121376, -21882204, 2974968, 2977884, -771768, -107892, 34992]
private theorem avoid0 : Five.Avoid P0 5 := by decide +kernel

theorem dropZ001s22212 {a b c d : Rat}
    (e0 : 6*a^2+6*a*b+12*a+6*b+2=0)
    (e1 : -3*a^2-6*a*b-6*a+6*b-3*c^2+6*c-1=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c-3*d^2+6*d-1=0)
    (e3 : 6*c*d-6*c+6*d^2-12*d+4=0)
    : False := by
  have g0 : 12*b^3-3*b^2*c^2+6*b^2*c+46*b^2-24*b*c^2+48*b*c+3*c^4-12*c^3+12*c^2=0 := by
    apply combine e0 e1 2
      (a*b+2*b^2+5*b-c^2+2*c)
      (2*a*b+2*b^2+10*b-2*c^2+4*c) (by decide)
    grind
  have g1 : 36*b^2*c^2-72*b^2*c+36*b^2+54*b*c^3-198*b*c^2+156*b*c-12*b+18*c^4-108*c^3+150*c^2-24*c+1=0 := by
    apply combine e2 e3 2
      (12*b*c-12*b+12*c^2+6*c*d-30*c+2)
      (6*b*c-6*b+9*c^2+3*c*d-15*c+1) (by decide)
    grind
  have g2 : 34992*c^13-107892*c^12-771768*c^11+2977884*c^10+2974968*c^9-21882204*c^8+16121376*c^7+32817645*c^6-59348304*c^5+35969127*c^4-9836832*c^3+1340404*c^2-89088*c+2304=0 := by
    apply combine g0 g1 1
      (-5832*b*c^9+60264*b*c^8-137376*b*c^7-273456*b*c^6+1691064*b*c^5-3085992*b*c^4+2825712*b*c^3-1362528*b*c^2+309312*b*c-21168*b-2916*c^10+54432*c^9-229392*c^8+39528*c^7+1842048*c^6-4936464*c^5+5854464*c^4-3565152*c^3+1067148*c^2-128952*c+5256)
      (1944*b^2*c^7-16200*b^2*c^6+11448*b^2*c^5+130248*b^2*c^4-314640*b^2*c^3+269136*b^2*c^2-88992*b^2*c+7056*b^2-486*b*c^9+3078*b*c^8+9450*b*c^7-99306*b*c^6+79236*b*c^5+587484*b*c^4-1364592*b*c^3+1111152*b*c^2-353664*b*c+27648*b+486*c^10-6156*c^9+29484*c^8-9828*c^7-275193*c^6+660096*c^5-471321*c^4-11328*c^3+120724*c^2-33792*c+2304) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 c) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
