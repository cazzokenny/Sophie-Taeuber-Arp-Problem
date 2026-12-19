import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [3, -12, 8, 6]
private theorem avoid0 : Five.Avoid P0 7 := by decide +kernel

private def P1 : Five.Co := [40368, -322944, 1019228, -1605832, 1282877, -399588, -84297, 83754, -10836, -3078, 648]
private theorem avoid1 : Five.Avoid P1 13 := by decide +kernel

theorem dropZ001s11115 {a b c d : Rat}
    (e0 : 6*a^2+6*a*b+12*a+6*b+4=0)
    (e1 : -3*a^2-6*a*b-6*a+6*b-3*c^2+6*c+1=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c-3*d^2+6*d+1=0)
    (e3 : 6*c*d-6*c+6*d^2-12*d+4=0)
    : False := by
  have g0 : 12*b^3-3*b^2*c^2+6*b^2*c+50*b^2-24*b*c^2+48*b*c+24*b+3*c^4-12*c^3+6*c^2+12*c+3=0 := by
    apply combine e0 e1 2
      (a*b+2*b^2+5*b-c^2+2*c+1)
      (2*a*b+2*b^2+10*b-2*c^2+4*c+2) (by decide)
    grind
  have g1 : 12*b^2*c^2-24*b^2*c+12*b^2+18*b*c^3-66*b*c^2+60*b*c-12*b+6*c^4-36*c^3+56*c^2-24*c+3=0 := by
    apply combine e2 e3 2
      (4*b*c-4*b+4*c^2+2*c*d-10*c+2)
      (2*b*c-2*b+3*c^2+c*d-5*c+1) (by decide)
    grind
  have g2 : 3888*c^13-13284*c^12-97416*c^11+454716*c^10+285048*c^9-4109460*c^8+5763384*c^7+5170189*c^6-23324576*c^5+29334775*c^4-19389576*c^3+7255956*c^2-1453248*c+121104=0 := by
    apply combine g0 g1 1
      (-648*b*c^9+6696*b*c^8-14688*b*c^7-41040*b*c^6+245304*b*c^5-487080*b*c^4+509616*b*c^3-299520*b*c^2+93312*b*c-11952*b-324*c^10+6048*c^9-25992*c^8+792*c^7+263472*c^6-793392*c^5+1135080*c^4-913488*c^3+419820*c^2-102168*c+10152)
      (648*b^2*c^7-5400*b^2*c^6+3240*b^2*c^5+52920*b^2*c^4-142704*b^2*c^3+148752*b^2*c^2-69408*b^2*c+11952*b^2-162*b*c^9+1026*b*c^8+3510*b*c^7-36630*b*c^6+31572*b*c^5+246396*b*c^4-665904*b*c^3+675216*b*c^2-306624*b*c+51600*b+162*c^10-2052*c^9+9378*c^8+2052*c^7-123813*c^6+295824*c^5-157243*c^4-247240*c^3+374144*c^2-181128*c+30216) (by decide)
    grind
  apply stop g2 (nz (Five.noRoot (by decide) avoid0 c) (Five.noRoot (by decide) avoid1 c)) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0,P1]
  grind

end Branch69
