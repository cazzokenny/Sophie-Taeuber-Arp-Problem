import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [-49, 156, -102, -36, 27]
private theorem avoid0 : Five.Avoid P0 5 := by decide +kernel

private def P1 : Five.Co := [673081, -4637634, 13386915, -20984976, 19302687, -10430370, 3059937, -351972, -24084, 6480]
private theorem avoid1 : Five.Avoid P1 13 := by decide +kernel

theorem dropZ100s21123 {a b c d : Rat}
    (e0 : 3*a^2+6*a*b+12*a+6*b+2=0)
    (e1 : -6*a*b-6*a+6*b-3*c^2+6*c+1=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c+6*d+1=0)
    (e3 : 6*c*d-6*c+3*d^2-12*d+2=0)
    : False := by
  have g0 : 144*b^3-36*b^2*c^2+72*b^2*c+432*b^2-144*b*c^2+288*b*c+312*b+9*c^4-36*c^3-42*c^2+156*c+49=0 := by
    apply combine e0 e1 1
      (12*b^2+24*b+12)
      (6*a*b+6*a+12*b^2+42*b-3*c^2+6*c+25) (by decide)
    grind
  have g1 : 36*b^2*c^2-72*b^2*c+36*b^2+108*b*c^3-396*b*c^2+444*b*c-156*b+45*c^4-288*c^3+510*c^2-312*c+49=0 := by
    apply combine e2 e3 1
      (6*b*c-6*b+15*c^2+6*c*d-42*c-6*d+25)
      (12*c^2-24*c+12) (by decide)
    grind
  have g2 : -174960*c^13+883548*c^12+9297180*c^11-98756739*c^10+359951202*c^9-530824779*c^8-297003456*c^7+2629042866*c^6-5055629796*c^5+5399825238*c^4-3565430316*c^3+1448084001*c^2-332244702*c+32980969=0 := by
    apply combine g0 g1 1
      (-972*b*c^9+648*b*c^8+54324*b*c^7-332316*b*c^6+933876*b*c^5-1509300*b*c^4+1488780*b*c^3-888516*b*c^2+295704*b*c-42228*b-2430*c^10+5832*c^9+125469*c^8-1001916*c^7+3541572*c^6-7340148*c^5+9639990*c^4-8147220*c^3+4306122*c^2-1297764*c+170493)
      (3888*b^2*c^7+5184*b^2*c^6-210816*b^2*c^5+902448*b^2*c^4-1719792*b^2*c^3+1695168*b^2*c^2-844992*b^2*c+168912*b^2-972*b*c^9-1296*b*c^8+66960*b*c^7-173880*b*c^6-533844*b*c^5+3259476*b*c^4-6332688*b*c^3+6063912*b*c^2-2904384*b*c+556716*b+486*c^10-3888*c^9-33453*c^8+354564*c^7-984051*c^6+379746*c^5+3123621*c^4-6817368*c^3+6303201*c^2-2825382*c+502588) (by decide)
    grind
  apply stop g2 (nz (Five.noRoot (by decide) avoid0 c) (Five.noRoot (by decide) avoid1 c)) (-1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0,P1]
  grind

end Branch69
