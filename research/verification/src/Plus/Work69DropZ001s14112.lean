import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [1764, -40824, 374952, -1741260, 4289443, -5220704, 1921309, 1904040, -1894020, 200376, 289260, -75384, -11340, 3888]
private theorem avoid0 : Five.Avoid P0 13 := by decide +kernel

theorem dropZ001s14112 {a b c d : Rat}
    (e0 : 6*a^2+6*a*b+12*a+6*b+4=0)
    (e1 : -3*a^2-6*a*b-6*a+6*b-3*c^2+6*c-5=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c-3*d^2+6*d+1=0)
    (e3 : 6*c*d-6*c+6*d^2-12*d+4=0)
    : False := by
  have g0 : 12*b^3-3*b^2*c^2+6*b^2*c+44*b^2-24*b*c^2+48*b*c-24*b+3*c^4-12*c^3+18*c^2-12*c+3=0 := by
    apply combine e0 e1 2
      (a*b+2*b^2+5*b-c^2+2*c-1)
      (2*a*b+2*b^2+10*b-2*c^2+4*c-2) (by decide)
    grind
  have g1 : 12*b^2*c^2-24*b^2*c+12*b^2+18*b*c^3-66*b*c^2+60*b*c-12*b+6*c^4-36*c^3+56*c^2-24*c+3=0 := by
    apply combine e2 e3 2
      (4*b*c-4*b+4*c^2+2*c*d-10*c+2)
      (2*b*c-2*b+3*c^2+c*d-5*c+1) (by decide)
    grind
  have g2 : 3888*c^13-11340*c^12-75384*c^11+289260*c^10+200376*c^9-1894020*c^8+1904040*c^7+1921309*c^6-5220704*c^5+4289443*c^4-1741260*c^3+374952*c^2-40824*c+1764=0 := by
    apply combine g0 g1 1
      (-648*b*c^9+6696*b*c^8-15984*b*c^7-24192*b*c^6+172728*b*c^5-331560*b*c^4+321696*b*c^3-168624*b*c^2+44064*b*c-4176*b-324*c^10+6048*c^9-25776*c^8+11160*c^7+178080*c^6-523536*c^5+687096*c^4-487248*c^3+187548*c^2-35640*c+2592)
      (648*b^2*c^7-5400*b^2*c^6+4536*b^2*c^5+38664*b^2*c^4-99936*b^2*c^3+93024*b^2*c^2-35712*b^2*c+4176*b^2-162*b*c^9+1026*b*c^8+2862*b*c^7-31878*b*c^6+30708*b*c^5+169140*b*c^4-433992*b*c^3+392040*b*c^2-146640*b*c+16896*b+162*c^10-2052*c^9+10242*c^8-7236*c^7-76221*c^6+215472*c^5-235159*c^4+133052*c^3-52324*c^2+16368*c-2004) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 c) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
