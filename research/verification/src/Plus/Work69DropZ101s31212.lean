import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [-59049, 1155222, -9108043, 37582350, -87378924, 112048290, -64618299, -7757964, 29116665, -12147570, 83349, 1144530, -285039, 21870]
private theorem avoid0 : Five.Avoid P0 13 := by decide +kernel

theorem dropZ101s31212 {a b c d : Rat}
    (e0 : 3*a^2+6*a*b+12*a+6*b=0)
    (e1 : -6*a*b-6*a+6*b-3*c^2+6*c+1=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c-3*d^2+6*d-1=0)
    (e3 : 6*c*d-6*c+6*d^2-12*d+4=0)
    : False := by
  have g0 : 144*b^3-36*b^2*c^2+72*b^2*c+408*b^2-144*b*c^2+288*b*c+264*b+9*c^4-36*c^3-42*c^2+156*c+25=0 := by
    apply combine e0 e1 1
      (12*b^2+24*b+12)
      (6*a*b+6*a+12*b^2+42*b-3*c^2+6*c+25) (by decide)
    grind
  have g1 : 36*b^2*c^2-72*b^2*c+36*b^2+54*b*c^3-198*b*c^2+156*b*c-12*b+18*c^4-108*c^3+150*c^2-24*c+1=0 := by
    apply combine e2 e3 2
      (12*b*c-12*b+12*c^2+6*c*d-30*c+2)
      (6*b*c-6*b+9*c^2+3*c*d-15*c+1) (by decide)
    grind
  have g2 : -21870*c^13+285039*c^12-1144530*c^11-83349*c^10+12147570*c^9-29116665*c^8+7757964*c^7+64618299*c^6-112048290*c^5+87378924*c^4-37582350*c^3+9108043*c^2-1155222*c+59049=0 := by
    apply combine g0 g1 1
      (-486*b*c^9+3726*b*c^8-3024*b*c^7-45252*b*c^6+174186*b*c^5-290646*b*c^4+263772*b*c^3-133848*b*c^2+35280*b*c-3708*b-486*c^10+5022*c^9-13743*c^8-24246*c^7+212562*c^6-490680*c^5+571374*c^4-367836*c^3+128682*c^2-21996*c+1347)
      (1944*b^2*c^7-11016*b^2*c^6-11880*b^2*c^5+168264*b^2*c^4-348336*b^2*c^3+297648*b^2*c^2-111456*b^2*c+14832*b^2-486*b*c^9+2754*b*c^8+8154*b*c^7-64098*b*c^6-9756*b*c^5+563940*b*c^4-1124112*b*c^3+904728*b*c^2-322704*b*c+41580*b+243*c^10-3240*c^9+10152*c^8+25218*c^7-171945*c^6+172782*c^5+343185*c^4-807186*c^3+617371*c^2-206478*c+25374) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 c) (-1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
