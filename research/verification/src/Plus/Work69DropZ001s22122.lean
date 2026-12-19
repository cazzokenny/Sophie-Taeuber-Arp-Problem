import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [10000, -208000, 1722304, -7256304, 16404876, -18605808, 6392916, 6151680, -5715090, 531846, 789021, -187110, -28431, 8748]
private theorem avoid0 : Five.Avoid P0 7 := by decide +kernel

theorem dropZ001s22122 {a b c d : Rat}
    (e0 : 6*a^2+6*a*b+12*a+6*b+2=0)
    (e1 : -3*a^2-6*a*b-6*a+6*b-3*c^2+6*c-1=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c-3*d^2+6*d+1=0)
    (e3 : 6*c*d-6*c+6*d^2-12*d+2=0)
    : False := by
  have g0 : 12*b^3-3*b^2*c^2+6*b^2*c+46*b^2-24*b*c^2+48*b*c+3*c^4-12*c^3+12*c^2=0 := by
    apply combine e0 e1 2
      (a*b+2*b^2+5*b-c^2+2*c)
      (2*a*b+2*b^2+10*b-2*c^2+4*c) (by decide)
    grind
  have g1 : 18*b^2*c^2-36*b^2*c+18*b^2+27*b*c^3-99*b*c^2+84*b*c-12*b+9*c^4-54*c^3+78*c^2-24*c+2=0 := by
    apply combine e2 e3 4
      (12*b*c-12*b+12*c^2+6*c*d-30*c+4)
      (6*b*c-6*b+9*c^2+3*c*d-15*c+2) (by decide)
    grind
  have g2 : 8748*c^13-28431*c^12-187110*c^11+789021*c^10+531846*c^9-5715090*c^8+6151680*c^7+6392916*c^6-18605808*c^5+16404876*c^4-7256304*c^3+1722304*c^2-208000*c+10000=0 := by
    apply combine g0 g1 1
      (-1458*b*c^9+15066*b*c^8-34668*b*c^7-69336*b*c^6+441990*b*c^5-838134*b*c^4+811512*b*c^3-426924*b*c^2+113184*b*c-11232*b-729*c^10+13608*c^9-58158*c^8+13770*c^7+473985*c^6-1349082*c^5+1736586*c^4-1200672*c^3+445716*c^2-80568*c+5544)
      (972*b^2*c^7-8100*b^2*c^6+5940*b^2*c^5+66204*b^2*c^4-168192*b^2*c^3+156168*b^2*c^2-60480*b^2*c+7488*b^2-243*b*c^9+1539*b*c^8+4671*b*c^7-49923*b*c^6+43488*b*c^5+294372*b*c^4-734556*b*c^3+657708*b*c^2-247056*b*c+30000*b+243*c^10-3078*c^9+14769*c^8-5130*c^7-141462*c^6+358164*c^5-286602*c^4-1824*c^3+104888*c^2-44000*c+5000) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 c) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
