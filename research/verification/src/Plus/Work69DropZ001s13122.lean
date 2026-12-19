import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [3364, -86536, 873772, -4403592, 11631354, -15098886, 6414741, 4656906, -5100138, 605718, 714420, -182250, -26973, 8748]
private theorem avoid0 : Five.Avoid P0 5 := by decide +kernel

theorem dropZ001s13122 {a b c d : Rat}
    (e0 : 6*a^2+6*a*b+12*a+6*b+4=0)
    (e1 : -3*a^2-6*a*b-6*a+6*b-3*c^2+6*c-3=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c-3*d^2+6*d+1=0)
    (e3 : 6*c*d-6*c+6*d^2-12*d+2=0)
    : False := by
  have g0 : 36*b^3-9*b^2*c^2+18*b^2*c+138*b^2-72*b*c^2+144*b*c-24*b+9*c^4-36*c^3+42*c^2-12*c+1=0 := by
    apply combine e0 e1 2
      (3*a*b+6*b^2+15*b-3*c^2+6*c-1)
      (6*a*b+6*b^2+30*b-6*c^2+12*c-2) (by decide)
    grind
  have g1 : 18*b^2*c^2-36*b^2*c+18*b^2+27*b*c^3-99*b*c^2+84*b*c-12*b+9*c^4-54*c^3+78*c^2-24*c+2=0 := by
    apply combine e2 e3 4
      (12*b*c-12*b+12*c^2+6*c*d-30*c+4)
      (6*b*c-6*b+9*c^2+3*c*d-15*c+2) (by decide)
    grind
  have g2 : 8748*c^13-26973*c^12-182250*c^11+714420*c^10+605718*c^9-5100138*c^8+4656906*c^7+6414741*c^6-15098886*c^5+11631354*c^4-4403592*c^3+873772*c^2-86536*c+3364=0 := by
    apply combine g0 g1 1
      (-486*b*c^9+5022*b*c^8-11556*b*c^7-22248*b*c^6+142146*b*c^5-266418*b*c^4+253224*b*c^3-129348*b*c^2+32544*b*c-2880*b-243*c^10+4536*c^9-19170*c^8+4158*c^7+153927*c^6-429894*c^5+540882*c^4-361920*c^3+127584*c^2-21168*c+1308)
      (972*b^2*c^7-8100*b^2*c^6+5940*b^2*c^5+64476*b^2*c^4-161280*b^2*c^3+145800*b^2*c^2-53568*b^2*c+5760*b^2-243*b*c^9+1539*b*c^8+4671*b*c^7-49923*b*c^6+43488*b*c^5+287676*b*c^4-707772*b*c^3+617532*b*c^2-220272*b*c+23304*b+243*c^10-3078*c^9+14877*c^8-5994*c^7-135540*c^6+346500*c^5-303402*c^4+70308*c^3+28526*c^2-12500*c+1028) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 c) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
