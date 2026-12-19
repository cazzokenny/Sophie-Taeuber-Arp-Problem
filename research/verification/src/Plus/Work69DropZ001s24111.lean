import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [256, -8832, 115236, -722336, 2253063, -3203472, 1238977, 1536960, -1546500, 146520, 269280, -70200, -11340, 3888]
private theorem avoid0 : Five.Avoid P0 13 := by decide +kernel

theorem dropZ001s24111 {a b c d : Rat}
    (e0 : 6*a^2+6*a*b+12*a+6*b+2=0)
    (e1 : -3*a^2-6*a*b-6*a+6*b-3*c^2+6*c-5=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c-3*d^2+6*d+1=0)
    (e3 : 6*c*d-6*c+6*d^2-12*d+4=0)
    : False := by
  have g0 : 36*b^3-9*b^2*c^2+18*b^2*c+126*b^2-72*b*c^2+144*b*c-96*b+9*c^4-36*c^3+60*c^2-48*c+16=0 := by
    apply combine e0 e1 2
      (3*a*b+6*b^2+15*b-3*c^2+6*c-4)
      (6*a*b+6*b^2+30*b-6*c^2+12*c-8) (by decide)
    grind
  have g1 : 12*b^2*c^2-24*b^2*c+12*b^2+18*b*c^3-66*b*c^2+60*b*c-12*b+6*c^4-36*c^3+56*c^2-24*c+3=0 := by
    apply combine e2 e3 2
      (4*b*c-4*b+4*c^2+2*c*d-10*c+2)
      (2*b*c-2*b+3*c^2+c*d-5*c+1) (by decide)
    grind
  have g2 : 3888*c^13-11340*c^12-70200*c^11+269280*c^10+146520*c^9-1546500*c^8+1536960*c^7+1238977*c^6-3203472*c^5+2253063*c^4-722336*c^3+115236*c^2-8832*c+256=0 := by
    apply combine g0 g1 1
      (-216*b*c^9+2232*b*c^8-5472*b*c^7-6576*b*c^6+51816*b*c^5-99000*b*c^4+94032*b*c^3-47424*b*c^2+11520*b*c-912*b-108*c^10+2016*c^9-8664*c^8+5064*c^7+51808*c^6-154224*c^5+198696*c^4-135920*c^3+49236*c^2-8424*c+520)
      (648*b^2*c^7-5400*b^2*c^6+4968*b^2*c^5+35064*b^2*c^4-90288*b^2*c^3+81360*b^2*c^2-29088*b^2*c+2736*b^2-162*b*c^9+1026*b*c^8+2646*b*c^7-30294*b*c^6+30132*b*c^5+150252*b*c^4-380976*b*c^3+332208*b*c^2-115584*b*c+10752*b+162*c^10-2052*c^9+10458*c^8-9756*c^7-63825*c^6+192240*c^5-230715*c^4+166464*c^3-88788*c^2+28800*c-2688) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 c) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
