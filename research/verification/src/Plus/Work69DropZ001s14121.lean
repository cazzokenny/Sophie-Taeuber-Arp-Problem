import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [36, -2568, 65500, -749256, 3821052, -7435350, 4417965, 2684394, -3751542, 545454, 597456, -165726, -25515, 8748]
private theorem avoid0 : Five.Avoid P0 5 := by decide +kernel

theorem dropZ001s14121 {a b c d : Rat}
    (e0 : 6*a^2+6*a*b+12*a+6*b+4=0)
    (e1 : -3*a^2-6*a*b-6*a+6*b-3*c^2+6*c-5=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c-3*d^2+6*d+1=0)
    (e3 : 6*c*d-6*c+6*d^2-12*d+2=0)
    : False := by
  have g0 : 12*b^3-3*b^2*c^2+6*b^2*c+44*b^2-24*b*c^2+48*b*c-24*b+3*c^4-12*c^3+18*c^2-12*c+3=0 := by
    apply combine e0 e1 2
      (a*b+2*b^2+5*b-c^2+2*c-1)
      (2*a*b+2*b^2+10*b-2*c^2+4*c-2) (by decide)
    grind
  have g1 : 18*b^2*c^2-36*b^2*c+18*b^2+27*b*c^3-99*b*c^2+84*b*c-12*b+9*c^4-54*c^3+78*c^2-24*c+2=0 := by
    apply combine e2 e3 4
      (12*b*c-12*b+12*c^2+6*c*d-30*c+4)
      (6*b*c-6*b+9*c^2+3*c*d-15*c+2) (by decide)
    grind
  have g2 : 8748*c^13-25515*c^12-165726*c^11+597456*c^10+545454*c^9-3751542*c^8+2684394*c^7+4417965*c^6-7435350*c^5+3821052*c^4-749256*c^3+65500*c^2-2568*c+36=0 := by
    apply combine g0 g1 1
      (-1458*b*c^9+15066*b*c^8-35640*b*c^7-54108*b*c^6+372222*b*c^5-683694*b*c^4+620892*b*c^3-292032*b*c^2+61776*b*c-3024*b-729*c^10+13608*c^9-57348*c^8+20250*c^7+399033*c^6-1097226*c^5+1316304*c^4-811224*c^3+246024*c^2-29808*c+1116)
      (972*b^2*c^7-8100*b^2*c^6+6588*b^2*c^5+57348*b^2*c^4-140040*b^2*c^3+118368*b^2*c^2-37152*b^2*c+2016*b^2-243*b*c^9+1539*b*c^8+4347*b*c^7-47547*b*c^6+42912*b*c^5+250920*b*c^4-599088*b*c^3+487488*b*c^2-148320*b*c+7992*b+243*c^10-3078*c^9+15309*c^8-10638*c^7-111312*c^6+302724*c^5-321246*c^4+197940*c^3-97570*c^2+30252*c-1656) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 c) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
