import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [-30625, 427350, -2457991, 7564914, -13357810, 13010046, -4951419, -2504304, 3413169, -1158246, -62451, 135270, -31833, 2430]
private theorem avoid0 : Five.Avoid P0 13 := by decide +kernel

theorem dropZ101s32112 {a b c d : Rat}
    (e0 : 3*a^2+6*a*b+12*a+6*b=0)
    (e1 : -6*a*b-6*a+6*b-3*c^2+6*c-1=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c-3*d^2+6*d+1=0)
    (e3 : 6*c*d-6*c+6*d^2-12*d+4=0)
    : False := by
  have g0 : 144*b^3-36*b^2*c^2+72*b^2*c+384*b^2-144*b*c^2+288*b*c+168*b+9*c^4-36*c^3-30*c^2+132*c-23=0 := by
    apply combine e0 e1 1
      (12*b^2+24*b+12)
      (6*a*b+6*a+12*b^2+42*b-3*c^2+6*c+23) (by decide)
    grind
  have g1 : 12*b^2*c^2-24*b^2*c+12*b^2+18*b*c^3-66*b*c^2+60*b*c-12*b+6*c^4-36*c^3+56*c^2-24*c+3=0 := by
    apply combine e2 e3 2
      (4*b*c-4*b+4*c^2+2*c*d-10*c+2)
      (2*b*c-2*b+3*c^2+c*d-5*c+1) (by decide)
    grind
  have g2 : -2430*c^13+31833*c^12-135270*c^11+62451*c^10+1158246*c^9-3413169*c^8+2504304*c^7+4951419*c^6-13010046*c^5+13357810*c^4-7564914*c^3+2457991*c^2-427350*c+30625=0 := by
    apply combine g0 g1 1
      (-54*b*c^9+414*b*c^8-396*b*c^7-4704*b*c^6+19146*b*c^5-33750*b*c^4+32832*b*c^3-18228*b*c^2+5400*b*c-660*b-54*c^10+558*c^9-1611*c^8-2034*c^7+22362*c^6-56504*c^5+73560*c^4-55120*c^3+23774*c^2-5436*c+505)
      (648*b^2*c^7-3672*b^2*c^6-3240*b^2*c^5+53640*b^2*c^4-119232*b^2*c^3+112896*b^2*c^2-48960*b^2*c+7920*b^2-162*b*c^9+918*b*c^8+2430*b*c^7-20286*b*c^6+468*b*c^5+173676*b*c^4-383304*b*c^3+349488*b*c^2-146208*b*c+22980*b+81*c^10-1080*c^9+3564*c^8+6606*c^7-53865*c^6+69330*c^5+75519*c^4-253586*c^3+233357*c^2-93706*c+14080) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 c) (-1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
