import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [4, -136, -11864, 232884, 8327667, -27942624, 22927725, 8462016, -16204644, 2679480, 2504844, -705672, -102060, 34992]
private theorem avoid0 : Five.Avoid P0 7 := by decide +kernel

theorem dropZ001s23211 {a b c d : Rat}
    (e0 : 6*a^2+6*a*b+12*a+6*b+2=0)
    (e1 : -3*a^2-6*a*b-6*a+6*b-3*c^2+6*c-3=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c-3*d^2+6*d-1=0)
    (e3 : 6*c*d-6*c+6*d^2-12*d+4=0)
    : False := by
  have g0 : 36*b^3-9*b^2*c^2+18*b^2*c+132*b^2-72*b*c^2+144*b*c-48*b+9*c^4-36*c^3+48*c^2-24*c+4=0 := by
    apply combine e0 e1 2
      (3*a*b+6*b^2+15*b-3*c^2+6*c-2)
      (6*a*b+6*b^2+30*b-6*c^2+12*c-4) (by decide)
    grind
  have g1 : 36*b^2*c^2-72*b^2*c+36*b^2+54*b*c^3-198*b*c^2+156*b*c-12*b+18*c^4-108*c^3+150*c^2-24*c+1=0 := by
    apply combine e2 e3 2
      (12*b*c-12*b+12*c^2+6*c*d-30*c+2)
      (6*b*c-6*b+9*c^2+3*c*d-15*c+1) (by decide)
    grind
  have g2 : 34992*c^13-102060*c^12-705672*c^11+2504844*c^10+2679480*c^9-16204644*c^8+8462016*c^7+22927725*c^6-27942624*c^5+8327667*c^4+232884*c^3-11864*c^2-136*c+4=0 := by
    apply combine g0 g1 1
      (-1944*b*c^9+20088*b*c^8-47088*b*c^7-74304*b*c^6+491688*b*c^5-876024*b*c^4+759744*b*c^3-329040*b*c^2+56736*b*c+144*b-972*c^10+18144*c^9-76248*c^8+23544*c^7+530496*c^6-1392336*c^5+1557360*c^4-847968*c^3+196740*c^2-8712*c-48)
      (1944*b^2*c^7-16200*b^2*c^6+12744*b^2*c^5+115992*b^2*c^4-272448*b^2*c^3+215136*b^2*c^2-57024*b^2*c-144*b^2-486*b*c^9+3078*b*c^8+8802*b*c^7-94554*b*c^6+78228*b*c^5+514116*b*c^4-1152120*b*c^3+862296*b*c^2-218832*b*c-528*b+486*c^10-6156*c^9+30348*c^8-19116*c^7-227097*c^6+575064*c^5-514245*c^4+244404*c^3-116672*c^2+38264*c+196) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 c) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
