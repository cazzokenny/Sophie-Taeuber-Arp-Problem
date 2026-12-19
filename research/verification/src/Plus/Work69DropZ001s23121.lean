import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [576, -20928, 290224, -1936992, 6427356, -9706248, 4412016, 3849984, -4261464, 477414, 667521, -170586, -26973, 8748]
private theorem avoid0 : Five.Avoid P0 5 := by decide +kernel

theorem dropZ001s23121 {a b c d : Rat}
    (e0 : 6*a^2+6*a*b+12*a+6*b+2=0)
    (e1 : -3*a^2-6*a*b-6*a+6*b-3*c^2+6*c-3=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c-3*d^2+6*d+1=0)
    (e3 : 6*c*d-6*c+6*d^2-12*d+2=0)
    : False := by
  have g0 : 36*b^3-9*b^2*c^2+18*b^2*c+132*b^2-72*b*c^2+144*b*c-48*b+9*c^4-36*c^3+48*c^2-24*c+4=0 := by
    apply combine e0 e1 2
      (3*a*b+6*b^2+15*b-3*c^2+6*c-2)
      (6*a*b+6*b^2+30*b-6*c^2+12*c-4) (by decide)
    grind
  have g1 : 18*b^2*c^2-36*b^2*c+18*b^2+27*b*c^3-99*b*c^2+84*b*c-12*b+9*c^4-54*c^3+78*c^2-24*c+2=0 := by
    apply combine e2 e3 4
      (12*b*c-12*b+12*c^2+6*c*d-30*c+4)
      (6*b*c-6*b+9*c^2+3*c*d-15*c+2) (by decide)
    grind
  have g2 : 8748*c^13-26973*c^12-170586*c^11+667521*c^10+477414*c^9-4261464*c^8+3849984*c^7+4412016*c^6-9706248*c^5+6427356*c^4-1936992*c^3+290224*c^2-20928*c+576=0 := by
    apply combine g0 g1 1
      (-486*b*c^9+5022*b*c^8-11880*b*c^7-18900*b*c^6+129258*b*c^5-240858*b*c^4+224244*b*c^3-110304*b*c^2+25776*b*c-1872*b-243*c^10+4536*c^9-19332*c^8+7182*c^7+136935*c^6-384678*c^5+474588*c^4-305832*c^3+100836*c^2-14760*c+768)
      (972*b^2*c^7-8100*b^2*c^6+6588*b^2*c^5+59076*b^2*c^4-146952*b^2*c^3+128736*b^2*c^2-44064*b^2*c+3744*b^2-243*b*c^9+1539*b*c^8+4347*b*c^7-47547*b*c^6+42912*b*c^5+257616*b*c^4-625872*b*c^3+527664*b*c^2-175104*b*c+14688*b+243*c^10-3078*c^9+15201*c^8-9774*c^7-117378*c^6+315252*c^5-310026*c^4+142368*c^3-43888*c^2+13296*c-1248) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 c) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
