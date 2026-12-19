import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [-76729, 932382, -4773419, 13331278, -21772444, 20110894, -7879627, -2571096, 4021557, -1404126, -24795, 134190, -31995, 2430]
private theorem avoid0 : Five.Avoid P0 11 := by decide +kernel

theorem dropZ101s31113 {a b c d : Rat}
    (e0 : 3*a^2+6*a*b+12*a+6*b=0)
    (e1 : -6*a*b-6*a+6*b-3*c^2+6*c+1=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c-3*d^2+6*d+1=0)
    (e3 : 6*c*d-6*c+6*d^2-12*d+4=0)
    : False := by
  have g0 : 144*b^3-36*b^2*c^2+72*b^2*c+408*b^2-144*b*c^2+288*b*c+264*b+9*c^4-36*c^3-42*c^2+156*c+25=0 := by
    apply combine e0 e1 1
      (12*b^2+24*b+12)
      (6*a*b+6*a+12*b^2+42*b-3*c^2+6*c+25) (by decide)
    grind
  have g1 : 12*b^2*c^2-24*b^2*c+12*b^2+18*b*c^3-66*b*c^2+60*b*c-12*b+6*c^4-36*c^3+56*c^2-24*c+3=0 := by
    apply combine e2 e3 2
      (4*b*c-4*b+4*c^2+2*c*d-10*c+2)
      (2*b*c-2*b+3*c^2+c*d-5*c+1) (by decide)
    grind
  have g2 : -2430*c^13+31995*c^12-134190*c^11+24795*c^10+1404126*c^9-4021557*c^8+2571096*c^7+7879627*c^6-20110894*c^5+21772444*c^4-13331278*c^3+4773419*c^2-932382*c+76729=0 := by
    apply combine g0 g1 1
      (-54*b*c^9+414*b*c^8-360*b*c^7-5076*b*c^6+20586*b*c^5-36630*b*c^4+36132*b*c^3-20424*b*c^2+6192*b*c-780*b-54*c^10+558*c^9-1581*c^8-2466*c^7+24650*c^6-62632*c^5+82944*c^4-63696*c^3+28390*c^2-6780*c+667)
      (648*b^2*c^7-3672*b^2*c^6-3672*b^2*c^5+57240*b^2*c^4-128880*b^2*c^3+124560*b^2*c^2-55584*b^2*c+9360*b^2-162*b*c^9+918*b*c^8+2646*b*c^7-21726*b*c^6+900*b*c^5+189732*b*c^4-427152*b*c^3+398088*b*c^2-171120*b*c+27876*b+81*c^10-1080*c^9+3438*c^8+8190*c^7-60297*c^6+73458*c^5+107347*c^4-334134*c^3+312113*c^2-128834*c+20018) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 c) (-1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
