import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [-59049, 1157166, -8797735, 34155552, -73318425, 84538152, -38663712, -16972146, 27552555, -10156428, -390501, 1173690, -283581, 21870]
private theorem avoid0 : Five.Avoid P0 7 := by decide +kernel

theorem dropZ101s32121 {a b c d : Rat}
    (e0 : 3*a^2+6*a*b+12*a+6*b=0)
    (e1 : -6*a*b-6*a+6*b-3*c^2+6*c-1=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c-3*d^2+6*d+1=0)
    (e3 : 6*c*d-6*c+6*d^2-12*d+2=0)
    : False := by
  have g0 : 144*b^3-36*b^2*c^2+72*b^2*c+384*b^2-144*b*c^2+288*b*c+168*b+9*c^4-36*c^3-30*c^2+132*c-23=0 := by
    apply combine e0 e1 1
      (12*b^2+24*b+12)
      (6*a*b+6*a+12*b^2+42*b-3*c^2+6*c+23) (by decide)
    grind
  have g1 : 18*b^2*c^2-36*b^2*c+18*b^2+27*b*c^3-99*b*c^2+84*b*c-12*b+9*c^4-54*c^3+78*c^2-24*c+2=0 := by
    apply combine e2 e3 4
      (12*b*c-12*b+12*c^2+6*c*d-30*c+4)
      (6*b*c-6*b+9*c^2+3*c*d-15*c+2) (by decide)
    grind
  have g2 : -21870*c^13+283581*c^12-1173690*c^11+390501*c^10+10156428*c^9-27552555*c^8+16972146*c^7+38663712*c^6-84538152*c^5+73318425*c^4-34155552*c^3+8797735*c^2-1157166*c+59049=0 := by
    apply combine g0 g1 1
      (-486*b*c^9+3726*b*c^8-3456*b*c^7-42228*b*c^6+167274*b*c^5-285138*b*c^4+265500*b*c^3-139248*b*c^2+38304*b*c-4248*b-486*c^10+5022*c^9-14283*c^8-19494*c^7+198549*c^6-477666*c^5+581778*c^4-397740*c^3+151353*c^2-29178*c+2145)
      (3888*b^2*c^7-22032*b^2*c^6-20304*b^2*c^5+319248*b^2*c^4-679392*b^2*c^3+603072*b^2*c^2-238464*b^2*c+33984*b^2-972*b*c^9+5508*b*c^8+14796*b*c^7-120636*b*c^6-8064*b*c^5+1032624*b*c^4-2146944*b*c^3+1819632*b*c^2-692064*b*c+96120*b+486*c^10-6480*c^9+21168*c^8+40284*c^7-314784*c^6+377748*c^5+454740*c^4-1337196*c^3+1119110*c^2-405396*c+54192) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 c) (-1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
