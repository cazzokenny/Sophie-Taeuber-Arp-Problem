import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [-25, 108, -78, -36, 27]
private theorem avoid0 : Five.Avoid P0 11 := by decide +kernel

private def P1 : Five.Co := [543105, -3898074, 11673955, -18920520, 17937975, -9959274, 2991825, -351756, -23652, 6480]
private theorem avoid1 : Five.Avoid P1 7 := by decide +kernel

theorem dropZ100s31131 {a b c d : Rat}
    (e0 : 3*a^2+6*a*b+12*a+6*b=0)
    (e1 : -6*a*b-6*a+6*b-3*c^2+6*c+1=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c+6*d+1=0)
    (e3 : 6*c*d-6*c+3*d^2-12*d=0)
    : False := by
  have g0 : 144*b^3-36*b^2*c^2+72*b^2*c+408*b^2-144*b*c^2+288*b*c+264*b+9*c^4-36*c^3-42*c^2+156*c+25=0 := by
    apply combine e0 e1 1
      (12*b^2+24*b+12)
      (6*a*b+6*a+12*b^2+42*b-3*c^2+6*c+25) (by decide)
    grind
  have g1 : 36*b^2*c^2-72*b^2*c+36*b^2+108*b*c^3-396*b*c^2+444*b*c-156*b+45*c^4-288*c^3+486*c^2-264*c+25=0 := by
    apply combine e2 e3 1
      (6*b*c-6*b+15*c^2+6*c*d-42*c-6*d+25)
      (12*c^2-24*c+12) (by decide)
    grind
  have g2 : -174960*c^13+871884*c^12+9151380*c^11-95987187*c^10+351885546*c^9-572098491*c^8+47886768*c^7+1553223762*c^6-3136573332*c^5+3247439526*c^4-2018298132*c^3+755203057*c^2-156107190*c+13577625=0 := by
    apply combine g0 g1 1
      (-972*b*c^9+648*b*c^8+53676*b*c^7-327780*b*c^6+920412*b*c^5-1487340*b*c^4+1467540*b*c^3-876348*b*c^2+291888*b*c-41724*b-2430*c^10+5832*c^9+123579*c^8-988740*c^7+3506796*c^6-7301916*c^5+9641538*c^4-8195532*c^3+4357314*c^2-1321020*c+174579)
      (3888*b^2*c^7+5184*b^2*c^6-208224*b^2*c^5+889488*b^2*c^4-1694448*b^2*c^3+1670976*b^2*c^2-833760*b^2*c+166896*b^2-972*b*c^9-1296*b*c^8+65664*b*c^7-170424*b*c^6-489924*b*c^5+3008340*b*c^4-5799360*b*c^3+5506536*b*c^2-2616336*b*c+497772*b+486*c^10-3888*c^9-33075*c^8+347004*c^7-973971*c^6+558090*c^5+2293641*c^4-5261040*c^3+4825297*c^2-2121006*c+368526) (by decide)
    grind
  apply stop g2 (nz (Five.noRoot (by decide) avoid0 c) (Five.noRoot (by decide) avoid1 c)) (-1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0,P1]
  grind

end Branch69
