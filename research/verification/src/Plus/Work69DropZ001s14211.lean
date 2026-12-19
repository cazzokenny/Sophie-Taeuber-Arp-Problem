import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [100, 7640, 188824, 1614780, 1451835, -19424448, 21712473, 4437288, -14180940, 2912760, 2229768, -686232, -96228, 34992]
private theorem avoid0 : Five.Avoid P0 7 := by decide +kernel

theorem dropZ001s14211 {a b c d : Rat}
    (e0 : 6*a^2+6*a*b+12*a+6*b+4=0)
    (e1 : -3*a^2-6*a*b-6*a+6*b-3*c^2+6*c-5=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c-3*d^2+6*d-1=0)
    (e3 : 6*c*d-6*c+6*d^2-12*d+4=0)
    : False := by
  have g0 : 12*b^3-3*b^2*c^2+6*b^2*c+44*b^2-24*b*c^2+48*b*c-24*b+3*c^4-12*c^3+18*c^2-12*c+3=0 := by
    apply combine e0 e1 2
      (a*b+2*b^2+5*b-c^2+2*c-1)
      (2*a*b+2*b^2+10*b-2*c^2+4*c-2) (by decide)
    grind
  have g1 : 36*b^2*c^2-72*b^2*c+36*b^2+54*b*c^3-198*b*c^2+156*b*c-12*b+18*c^4-108*c^3+150*c^2-24*c+1=0 := by
    apply combine e2 e3 2
      (12*b*c-12*b+12*c^2+6*c*d-30*c+2)
      (6*b*c-6*b+9*c^2+3*c*d-15*c+1) (by decide)
    grind
  have g2 : 34992*c^13-96228*c^12-686232*c^11+2229768*c^10+2912760*c^9-14180940*c^8+4437288*c^7+21712473*c^6-19424448*c^5+1451835*c^4+1614780*c^3+188824*c^2+7640*c+100=0 := by
    apply combine g0 g1 1
      (-5832*b*c^9+60264*b*c^8-141264*b*c^7-212544*b*c^6+1412856*b*c^5-2472552*b*c^4+2071872*b*c^3-831600*b*c^2+108000*b*c+10800*b-2916*c^10+54432*c^9-226152*c^8+65448*c^7+1544400*c^6-3953232*c^5+4259520*c^4-2153376*c^3+398844*c^2+14472*c-1440)
      (1944*b^2*c^7-16200*b^2*c^6+12744*b^2*c^5+112536*b^2*c^4-258624*b^2*c^3+194400*b^2*c^2-43200*b^2*c-3600*b^2-486*b*c^9+3078*b*c^8+8802*b*c^7-94554*b*c^6+78228*b*c^5+500724*b*c^4-1098552*b*c^3+781944*b*c^2-165264*b*c-13920*b+486*c^10-6156*c^9+30564*c^8-20844*c^7-214965*c^6+550008*c^5-534381*c^4+341868*c^3-198548*c^2+53024*c+4420) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 c) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
