import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [13467, -123012, 412898, -564362, 15698, 810096, -791304, 67272, 328788, -224352, 61848, -7128, 216]
private theorem avoid0 : Five.Avoid P0 11 := by decide +kernel

theorem dropZ111s41112 {a b c d : Rat}
    (e0 : 12*a-3*b^2+6*b-2=0)
    (e1 : -6*a*b-6*a+6*b-3*c^2+6*c+1=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c-3*d^2+6*d+1=0)
    (e3 : 6*c*d-6*c+6*d^2-12*d+4=0)
    : False := by
  have g0 : 3*b^3-3*b^2-16*b+6*c^2-12*c=0 := by
    apply combine e0 e1 1
      (-b-1)
      (-2) (by decide)
    grind
  have g1 : 12*b^2*c^2-24*b^2*c+12*b^2+18*b*c^3-66*b*c^2+60*b*c-12*b+6*c^4-36*c^3+56*c^2-24*c+3=0 := by
    apply combine e2 e3 2
      (4*b*c-4*b+4*c^2+2*c*d-10*c+2)
      (2*b*c-2*b+3*c^2+c*d-5*c+1) (by decide)
    grind
  have g2 : 216*c^12-7128*c^11+61848*c^10-224352*c^9+328788*c^8+67272*c^7-791304*c^6+810096*c^5+15698*c^4-564362*c^3+412898*c^2-123012*c+13467=0 := by
    apply combine g0 g1 1
      (-1008*b*c^8+8352*b*c^7-25344*b*c^6+32448*b*c^5-4896*b*c^4-33888*b*c^3+39552*b*c^2-18432*b*c+3216*b-1080*c^9+11448*c^8-45720*c^7+83880*c^6-54912*c^5-46944*c^4+110352*c^3-80016*c^2+26208*c-3216)
      (252*b^2*c^6-1584*b^2*c^5+2916*b^2*c^4-696*b^2*c^3-3084*b^2*c^2+3000*b^2*c-804*b^2-108*b*c^7+432*b*c^6+144*b*c^5-2196*b*c^4+1938*b*c^3+1518*b*c^2-2532*b*c+804*b+36*c^8+108*c^7-2988*c^6+12432*c^5-17628*c^4+78*c^3+21454*c^2-17956*c+4489) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 c) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
