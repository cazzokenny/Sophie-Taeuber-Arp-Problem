import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [24336, -359424, 2175636, -6927816, 12249679, -11119184, 2618305, 3668448, -2798964, 189144, 374976, -84888, -12636, 3888]
private theorem avoid0 : Five.Avoid P0 7 := by decide +kernel

theorem dropZ001s22113 {a b c d : Rat}
    (e0 : 6*a^2+6*a*b+12*a+6*b+2=0)
    (e1 : -3*a^2-6*a*b-6*a+6*b-3*c^2+6*c-1=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c-3*d^2+6*d+1=0)
    (e3 : 6*c*d-6*c+6*d^2-12*d+4=0)
    : False := by
  have g0 : 12*b^3-3*b^2*c^2+6*b^2*c+46*b^2-24*b*c^2+48*b*c+3*c^4-12*c^3+12*c^2=0 := by
    apply combine e0 e1 2
      (a*b+2*b^2+5*b-c^2+2*c)
      (2*a*b+2*b^2+10*b-2*c^2+4*c) (by decide)
    grind
  have g1 : 12*b^2*c^2-24*b^2*c+12*b^2+18*b*c^3-66*b*c^2+60*b*c-12*b+6*c^4-36*c^3+56*c^2-24*c+3=0 := by
    apply combine e2 e3 2
      (4*b*c-4*b+4*c^2+2*c*d-10*c+2)
      (2*b*c-2*b+3*c^2+c*d-5*c+1) (by decide)
    grind
  have g2 : 3888*c^13-12636*c^12-84888*c^11+374976*c^10+189144*c^9-2798964*c^8+3668448*c^7+2618305*c^6-11119184*c^5+12249679*c^4-6927816*c^3+2175636*c^2-359424*c+24336=0 := by
    apply combine g0 g1 1
      (-648*b*c^9+6696*b*c^8-15552*b*c^7-30960*b*c^6+203832*b*c^5-400680*b*c^4+407376*b*c^3-229536*b*c^2+67392*b*c-7920*b-324*c^10+6048*c^9-26136*c^8+8280*c^7+211584*c^6-637968*c^5+883224*c^4-676560*c^3+291036*c^2-65016*c+5832)
      (648*b^2*c^7-5400*b^2*c^6+4104*b^2*c^5+44568*b^2*c^4-118800*b^2*c^3+118512*b^2*c^2-51552*b^2*c+7920*b^2-162*b*c^9+1026*b*c^8+3078*b*c^7-33462*b*c^6+31140*b*c^5+198156*b*c^4-525936*b*c^3+509328*b*c^2-215616*b*c+32448*b+162*c^10-2052*c^9+9882*c^8-3564*c^7-96369*c^6+252720*c^5-210643*c^4-14200*c^3+111164*c^2-54912*c+8112) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 c) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
