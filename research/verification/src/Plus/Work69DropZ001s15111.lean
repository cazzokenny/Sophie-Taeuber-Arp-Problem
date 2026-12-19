import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [16, -1152, 28308, -297272, 1366983, -2477472, 1305421, 1096440, -1362708, 177912, 239868, -68040, -10692, 3888]
private theorem avoid0 : Five.Avoid P0 11 := by decide +kernel

theorem dropZ001s15111 {a b c d : Rat}
    (e0 : 6*a^2+6*a*b+12*a+6*b+4=0)
    (e1 : -3*a^2-6*a*b-6*a+6*b-3*c^2+6*c-7=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c-3*d^2+6*d+1=0)
    (e3 : 6*c*d-6*c+6*d^2-12*d+4=0)
    : False := by
  have g0 : 36*b^3-9*b^2*c^2+18*b^2*c+126*b^2-72*b*c^2+144*b*c-120*b+9*c^4-36*c^3+66*c^2-60*c+25=0 := by
    apply combine e0 e1 2
      (3*a*b+6*b^2+15*b-3*c^2+6*c-5)
      (6*a*b+6*b^2+30*b-6*c^2+12*c-10) (by decide)
    grind
  have g1 : 12*b^2*c^2-24*b^2*c+12*b^2+18*b*c^3-66*b*c^2+60*b*c-12*b+6*c^4-36*c^3+56*c^2-24*c+3=0 := by
    apply combine e2 e3 2
      (4*b*c-4*b+4*c^2+2*c*d-10*c+2)
      (2*b*c-2*b+3*c^2+c*d-5*c+1) (by decide)
    grind
  have g2 : 3888*c^13-10692*c^12-68040*c^11+239868*c^10+177912*c^9-1362708*c^8+1096440*c^7+1305421*c^6-2477472*c^5+1366983*c^4-297272*c^3+28308*c^2-1152*c+16=0 := by
    apply combine g0 g1 1
      (-216*b*c^9+2232*b*c^8-5472*b*c^7-6192*b*c^6+49512*b*c^5-93240*b*c^4+86352*b*c^3-41664*b*c^2+9216*b*c-528*b-108*c^10+2016*c^9-8568*c^8+4872*c^7+50128*c^6-146064*c^5+183096*c^4-120176*c^3+40548*c^2-6024*c+280)
      (648*b^2*c^7-5400*b^2*c^6+4968*b^2*c^5+33912*b^2*c^4-85680*b^2*c^3+74448*b^2*c^2-24480*b^2*c+1584*b^2-162*b*c^9+1026*b*c^8+2646*b*c^7-30294*b*c^6+30132*b*c^5+145788*b*c^4-363120*b*c^3+305424*b*c^2-97728*b*c+6288*b+162*c^10-2052*c^9+10530*c^8-10332*c^7-59685*c^6+183312*c^5-234795*c^4+196008*c^3-117312*c^2+36792*c-2328) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 c) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
