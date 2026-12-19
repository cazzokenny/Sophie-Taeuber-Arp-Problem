import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [24964, -449352, 3258012, -12205512, 25015896, -26381574, 8979093, 7162074, -6684822, 672462, 837864, -198774, -28431, 8748]
private theorem avoid0 : Five.Avoid P0 7 := by decide +kernel

theorem dropZ001s12123 {a b c d : Rat}
    (e0 : 6*a^2+6*a*b+12*a+6*b+4=0)
    (e1 : -3*a^2-6*a*b-6*a+6*b-3*c^2+6*c-1=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c-3*d^2+6*d+1=0)
    (e3 : 6*c*d-6*c+6*d^2-12*d+2=0)
    : False := by
  have g0 : 36*b^3-9*b^2*c^2+18*b^2*c+144*b^2-72*b*c^2+144*b*c+24*b+9*c^4-36*c^3+30*c^2+12*c+1=0 := by
    apply combine e0 e1 2
      (3*a*b+6*b^2+15*b-3*c^2+6*c+1)
      (6*a*b+6*b^2+30*b-6*c^2+12*c+2) (by decide)
    grind
  have g1 : 18*b^2*c^2-36*b^2*c+18*b^2+27*b*c^3-99*b*c^2+84*b*c-12*b+9*c^4-54*c^3+78*c^2-24*c+2=0 := by
    apply combine e2 e3 4
      (12*b*c-12*b+12*c^2+6*c*d-30*c+4)
      (6*b*c-6*b+9*c^2+3*c*d-15*c+2) (by decide)
    grind
  have g2 : 8748*c^13-28431*c^12-198774*c^11+837864*c^10+672462*c^9-6684822*c^8+7162074*c^7+8979093*c^6-26381574*c^5+25015896*c^4-12205512*c^3+3258012*c^2-449352*c+24964=0 := by
    apply combine g0 g1 1
      (-486*b*c^9+5022*b*c^8-11232*b*c^7-26460*b*c^6+160218*b*c^5-304938*b*c^4+299484*b*c^3-161352*b*c^2+44496*b*c-4752*b-243*c^10+4536*c^9-19224*c^8+1566*c^7+175131*c^6-495774*c^5+647316*c^4-459192*c^3+177480*c^2-34128*c+2532)
      (972*b^2*c^7-8100*b^2*c^6+5292*b^2*c^5+71604*b^2*c^4-182520*b^2*c^3+173232*b^2*c^2-69984*b^2*c+9504*b^2-243*b*c^9+1539*b*c^8+4995*b*c^7-52299*b*c^6+43848*b*c^5+326232*b*c^4-821232*b*c^3+753264*b*c^2-295392*b*c+39288*b+243*c^10-3078*c^9+14445*c^8-1350*c^7-159264*c^6+386244*c^5-265950*c^4-104412*c^3+211086*c^2-88212*c+11216) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 c) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
