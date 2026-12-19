import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [4900, -93240, 713848, -2810868, 5988859, -6389808, 1824993, 2482608, -2121228, 166392, 320688, -77544, -11988, 3888]
private theorem avoid0 : Five.Avoid P0 17 := by decide +kernel

theorem dropZ001s23112 {a b c d : Rat}
    (e0 : 6*a^2+6*a*b+12*a+6*b+2=0)
    (e1 : -3*a^2-6*a*b-6*a+6*b-3*c^2+6*c-3=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c-3*d^2+6*d+1=0)
    (e3 : 6*c*d-6*c+6*d^2-12*d+4=0)
    : False := by
  have g0 : 36*b^3-9*b^2*c^2+18*b^2*c+132*b^2-72*b*c^2+144*b*c-48*b+9*c^4-36*c^3+48*c^2-24*c+4=0 := by
    apply combine e0 e1 2
      (3*a*b+6*b^2+15*b-3*c^2+6*c-2)
      (6*a*b+6*b^2+30*b-6*c^2+12*c-4) (by decide)
    grind
  have g1 : 12*b^2*c^2-24*b^2*c+12*b^2+18*b*c^3-66*b*c^2+60*b*c-12*b+6*c^4-36*c^3+56*c^2-24*c+3=0 := by
    apply combine e2 e3 2
      (4*b*c-4*b+4*c^2+2*c*d-10*c+2)
      (2*b*c-2*b+3*c^2+c*d-5*c+1) (by decide)
    grind
  have g2 : 3888*c^13-11988*c^12-77544*c^11+320688*c^10+166392*c^9-2121228*c^8+2482608*c^7+1824993*c^6-6389808*c^5+5988859*c^4-2810868*c^3+713848*c^2-93240*c+4900=0 := by
    apply combine g0 g1 1
      (-216*b*c^9+2232*b*c^8-5328*b*c^7-8448*b*c^6+59880*b*c^5-116280*b*c^4+114912*b*c^3-61968*b*c^2+16992*b*c-1776*b-108*c^10+2016*c^9-8688*c^8+3912*c^7+61104*c^6-183056*c^5+245592*c^4-179440*c^3+72164*c^2-14664*c+1168)
      (648*b^2*c^7-5400*b^2*c^6+4536*b^2*c^5+39816*b^2*c^4-104544*b^2*c^3+99936*b^2*c^2-40320*b^2*c+5328*b^2-162*b*c^9+1026*b*c^8+2862*b*c^7-31878*b*c^6+30708*b*c^5+173604*b*c^4-451848*b*c^3+418824*b*c^2-164496*b*c+21360*b+162*c^10-2052*c^9+10170*c^8-6660*c^7-80265*c^6+223824*c^5-227295*c^4+92212*c^3-8296*c^2-1576*c+76) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 c) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
