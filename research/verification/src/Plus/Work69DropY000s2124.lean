import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [-7309, 34356, -58086, 37908, -837, -7344, 1296]
private theorem avoid0 : Five.Avoid P0 5 := by decide +kernel

theorem dropY000s2124 {h u v : Rat}
    (e0 : -6*h*u+6*u^2+6*u-4=0)
    (e1 : -6*h*v+6*v^2+6*v-2=0)
    (e2 : 3*h^2+6*h-3*u^2-3*v^2-4=0)
    : False := by
  have g0 : 12*h^3-3*h^2*v^2+13*h^2-18*h*v^2-38*h+3*v^4+15*v^2+16=0 := by
    apply combine e0 e2 2
      (h^2+h*u+2*h-u-v^2-2)
      (2*h*u+8*h-2*u-2*v^2-6) (by decide)
    grind
  have g2 : -1296*h^6+7344*h^5+837*h^4-37908*h^3+58086*h^2-34356*h+7309=0 := by
    apply combine g0 e1 2
      (-216*h^3+432*h^2*v+1458*h^2-792*h*v-1980*h+360*v+762)
      (108*h^4*v+864*h^4-108*h^3*v^2+891*h^3*v+180*h^3-216*h^2*v^3-117*h^2*v^2-2817*h^2*v-3849*h^2+396*h*v^3+414*h*v^2+2577*h*v+4038*h-180*v^3-201*v^2-759*v-1213) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 h) (-1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
