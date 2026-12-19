import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [45796, -624024, 3508008, -10457972, 17490555, -15267168, 3798781, 4216776, -3261060, 253944, 396684, -90072, -12636, 3888]
private theorem avoid0 : Five.Avoid P0 7 := by decide +kernel

theorem dropZ001s12114 {a b c d : Rat}
    (e0 : 6*a^2+6*a*b+12*a+6*b+4=0)
    (e1 : -3*a^2-6*a*b-6*a+6*b-3*c^2+6*c-1=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c-3*d^2+6*d+1=0)
    (e3 : 6*c*d-6*c+6*d^2-12*d+4=0)
    : False := by
  have g0 : 36*b^3-9*b^2*c^2+18*b^2*c+144*b^2-72*b*c^2+144*b*c+24*b+9*c^4-36*c^3+30*c^2+12*c+1=0 := by
    apply combine e0 e1 2
      (3*a*b+6*b^2+15*b-3*c^2+6*c+1)
      (6*a*b+6*b^2+30*b-6*c^2+12*c+2) (by decide)
    grind
  have g1 : 12*b^2*c^2-24*b^2*c+12*b^2+18*b*c^3-66*b*c^2+60*b*c-12*b+6*c^4-36*c^3+56*c^2-24*c+3=0 := by
    apply combine e2 e3 2
      (4*b*c-4*b+4*c^2+2*c*d-10*c+2)
      (2*b*c-2*b+3*c^2+c*d-5*c+1) (by decide)
    grind
  have g2 : 3888*c^13-12636*c^12-90072*c^11+396684*c^10+253944*c^9-3261060*c^8+4216776*c^7+3798781*c^6-15267168*c^5+17490555*c^4-10457972*c^3+3508008*c^2-624024*c+45796=0 := by
    apply combine g0 g1 1
      (-216*b*c^9+2232*b*c^8-5040*b*c^7-11808*b*c^6+73704*b*c^5-145080*b*c^4+148992*b*c^3-85296*b*c^2+25632*b*c-3120*b-108*c^10+2016*c^9-8640*c^8+1416*c^7+78208*c^6-233712*c^5+326664*c^4-254576*c^3+112212*c^2-25896*c+2416)
      (648*b^2*c^7-5400*b^2*c^6+3672*b^2*c^5+48168*b^2*c^4-128448*b^2*c^3+130176*b^2*c^2-58176*b^2*c+9360*b^2-162*b*c^9+1026*b*c^8+3294*b*c^7-35046*b*c^6+31428*b*c^5+219444*b*c^4-585384*b*c^3+576936*b*c^2-251088*b*c+39552*b+162*c^10-2052*c^9+9666*c^8-1044*c^7-108285*c^6+271728*c^5-196191*c^4-89340*c^3+194556*c^2-93360*c+14460) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 c) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
