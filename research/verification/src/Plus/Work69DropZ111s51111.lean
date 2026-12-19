import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [5547, -54180, 182354, -203210, -184838, 637184, -434800, -177480, 411348, -237456, 62568, -7128, 216]
private theorem avoid0 : Five.Avoid P0 11 := by decide +kernel

theorem dropZ111s51111 {a b c d : Rat}
    (e0 : 12*a-3*b^2+6*b-4=0)
    (e1 : -6*a*b-6*a+6*b-3*c^2+6*c+1=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c-3*d^2+6*d+1=0)
    (e3 : 6*c*d-6*c+6*d^2-12*d+4=0)
    : False := by
  have g0 : 3*b^3-3*b^2-14*b+6*c^2-12*c+2=0 := by
    apply combine e0 e1 1
      (-b-1)
      (-2) (by decide)
    grind
  have g1 : 12*b^2*c^2-24*b^2*c+12*b^2+18*b*c^3-66*b*c^2+60*b*c-12*b+6*c^4-36*c^3+56*c^2-24*c+3=0 := by
    apply combine e2 e3 2
      (4*b*c-4*b+4*c^2+2*c*d-10*c+2)
      (2*b*c-2*b+3*c^2+c*d-5*c+1) (by decide)
    grind
  have g2 : 216*c^12-7128*c^11+62568*c^10-237456*c^9+411348*c^8-177480*c^7-434800*c^6+637184*c^5-184838*c^4-203210*c^3+182354*c^2-54180*c+5547=0 := by
    apply combine g0 g1 1
      (-1008*b*c^8+8352*b*c^7-25728*b*c^6+34752*b*c^5-10656*b*c^4-26208*b*c^3+33792*b*c^2-16128*b*c+2832*b-1080*c^9+11448*c^8-46296*c^7+88680*c^6-71040*c^5-18144*c^4+80592*c^3-62160*c^2+20448*c-2448)
      (252*b^2*c^6-1584*b^2*c^5+3012*b^2*c^4-1080*b^2*c^3-2508*b^2*c^2+2616*b^2*c-708*b^2-108*b*c^7+432*b*c^6+144*b*c^5-2388*b*c^4+2706*b*c^3+366*b*c^2-1764*b*c+612*b+36*c^8+108*c^7-2868*c^6+11904*c^5-17924*c^4+4078*c^3+14846*c^2-13636*c+3481) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 c) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
