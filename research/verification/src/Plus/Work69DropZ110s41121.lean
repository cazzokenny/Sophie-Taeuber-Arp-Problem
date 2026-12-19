import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [-2334311, 25668492, -117264750, 285748668, -385122429, 228790008, 99253836, -295499016, 246294351, -108936900, 26311554, -3000564, 91125]
private theorem avoid0 : Five.Avoid P0 13 := by decide +kernel

theorem dropZ110s41121 {a b c d : Rat}
    (e0 : 12*a-3*b^2+6*b-2=0)
    (e1 : -6*a*b-6*a+6*b-3*c^2+6*c+1=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c+6*d+1=0)
    (e3 : 6*c*d-6*c+3*d^2-12*d+2=0)
    : False := by
  have g0 : 3*b^3-3*b^2-16*b+6*c^2-12*c=0 := by
    apply combine e0 e1 1
      (-b-1)
      (-2) (by decide)
    grind
  have g1 : 36*b^2*c^2-72*b^2*c+36*b^2+108*b*c^3-396*b*c^2+444*b*c-156*b+45*c^4-288*c^3+510*c^2-312*c+49=0 := by
    apply combine e2 e3 1
      (6*b*c-6*b+15*c^2+6*c*d-42*c-6*d+25)
      (12*c^2-24*c+12) (by decide)
    grind
  have g2 : 91125*c^12-3000564*c^11+26311554*c^10-108936900*c^9+246294351*c^8-295499016*c^7+99253836*c^6+228790008*c^5-385122429*c^4+285748668*c^3-117264750*c^2+25668492*c-2334311=0 := by
    apply combine g0 g1 1
      (-120528*b*c^8+1057536*b*c^7-3950208*b*c^6+8221824*b*c^5-10437984*b*c^4+8273664*b*c^3-3991680*b*c^2+1067904*b*c-120528*b-303264*c^9+3122064*c^8-14007168*c^7+35894016*c^6-57844800*c^5+60746976*c^4-41528448*c^3+17791488*c^2-4322592*c+451728)
      (10044*b^2*c^6-68040*b^2*c^5+183060*b^2*c^4-250992*b^2*c^3+184788*b^2*c^2-68904*b^2*c+10044*b^2-4860*b*c^7+34668*b*c^6-91908*b*c^5+110484*b*c^4-49428*b*c^3-13212*b*c^2+18420*b*c-4164*b+2025*c^8-13284*c^7-20412*c^6+313308*c^5-905706*c^4+1243332*c^3-902748*c^2+331140*c-47639) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 c) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
