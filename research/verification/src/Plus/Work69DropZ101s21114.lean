import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [-109561, 1292886, -6456663, 17680466, -28527606, 26461182, -11204803, -1987872, 4347765, -1624734, 28053, 128790, -31833, 2430]
private theorem avoid0 : Five.Avoid P0 17 := by decide +kernel

theorem dropZ101s21114 {a b c d : Rat}
    (e0 : 3*a^2+6*a*b+12*a+6*b+2=0)
    (e1 : -6*a*b-6*a+6*b-3*c^2+6*c+1=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c-3*d^2+6*d+1=0)
    (e3 : 6*c*d-6*c+6*d^2-12*d+4=0)
    : False := by
  have g0 : 144*b^3-36*b^2*c^2+72*b^2*c+432*b^2-144*b*c^2+288*b*c+312*b+9*c^4-36*c^3-42*c^2+156*c+49=0 := by
    apply combine e0 e1 1
      (12*b^2+24*b+12)
      (6*a*b+6*a+12*b^2+42*b-3*c^2+6*c+25) (by decide)
    grind
  have g1 : 12*b^2*c^2-24*b^2*c+12*b^2+18*b*c^3-66*b*c^2+60*b*c-12*b+6*c^4-36*c^3+56*c^2-24*c+3=0 := by
    apply combine e2 e3 2
      (4*b*c-4*b+4*c^2+2*c*d-10*c+2)
      (2*b*c-2*b+3*c^2+c*d-5*c+1) (by decide)
    grind
  have g2 : -2430*c^13+31833*c^12-128790*c^11-28053*c^10+1624734*c^9-4347765*c^8+1987872*c^7+11204803*c^6-26461182*c^5+28527606*c^4-17680466*c^3+6456663*c^2-1292886*c+109561=0 := by
    apply combine g0 g1 1
      (-54*b*c^9+414*b*c^8-324*b*c^7-5400*b*c^6+21738*b*c^5-38790*b*c^4+38472*b*c^3-21900*b*c^2+6696*b*c-852*b-54*c^10+558*c^9-1539*c^8-2922*c^7+26686*c^6-67488*c^5+89748*c^4-69464*c^3+31290*c^2-7572*c+757)
      (648*b^2*c^7-3672*b^2*c^6-4104*b^2*c^5+60264*b^2*c^4-136224*b^2*c^3+132768*b^2*c^2-59904*b^2*c+10224*b^2-162*b*c^9+918*b*c^8+2862*b*c^7-23166*b*c^6+1188*b*c^5+205548*b*c^4-468456*b*c^3+441936*b*c^2-192480*b*c+31812*b+81*c^10-1080*c^9+3348*c^8+9486*c^7-65769*c^6+77922*c^5+128811*c^4-390618*c^3+367365*c^2-153402*c+24156) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 c) (-1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
