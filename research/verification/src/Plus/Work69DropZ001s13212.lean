import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [144, -10464, 288580, -3715800, 21767511, -46152144, 31525929, 10847304, -19445292, 3231576, 2684664, -752328, -102060, 34992]
private theorem avoid0 : Five.Avoid P0 11 := by decide +kernel

theorem dropZ001s13212 {a b c d : Rat}
    (e0 : 6*a^2+6*a*b+12*a+6*b+4=0)
    (e1 : -3*a^2-6*a*b-6*a+6*b-3*c^2+6*c-3=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c-3*d^2+6*d-1=0)
    (e3 : 6*c*d-6*c+6*d^2-12*d+4=0)
    : False := by
  have g0 : 36*b^3-9*b^2*c^2+18*b^2*c+138*b^2-72*b*c^2+144*b*c-24*b+9*c^4-36*c^3+42*c^2-12*c+1=0 := by
    apply combine e0 e1 2
      (3*a*b+6*b^2+15*b-3*c^2+6*c-1)
      (6*a*b+6*b^2+30*b-6*c^2+12*c-2) (by decide)
    grind
  have g1 : 36*b^2*c^2-72*b^2*c+36*b^2+54*b*c^3-198*b*c^2+156*b*c-12*b+18*c^4-108*c^3+150*c^2-24*c+1=0 := by
    apply combine e2 e3 2
      (12*b*c-12*b+12*c^2+6*c*d-30*c+2)
      (6*b*c-6*b+9*c^2+3*c*d-15*c+1) (by decide)
    grind
  have g2 : 34992*c^13-102060*c^12-752328*c^11+2684664*c^10+3231576*c^9-19445292*c^8+10847304*c^7+31525929*c^6-46152144*c^5+21767511*c^4-3715800*c^3+288580*c^2-10464*c+144=0 := by
    apply combine g0 g1 1
      (-1944*b*c^9+20088*b*c^8-45792*b*c^7-87696*b*c^6+542952*b*c^5-976824*b*c^4+872784*b*c^3-402336*b*c^2+82368*b*c-3600*b-972*c^10+18144*c^9-75600*c^8+11448*c^7+597744*c^6-1567440*c^5+1805328*c^4-1046688*c^3+283284*c^2-25992*c+744)
      (1944*b^2*c^7-16200*b^2*c^6+11448*b^2*c^5+126792*b^2*c^4-300816*b^2*c^3+248400*b^2*c^2-75168*b^2*c+3600*b^2-486*b*c^9+3078*b*c^8+9450*b*c^7-99306*b*c^6+79236*b*c^5+574092*b*c^4-1311024*b*c^3+1030800*b*c^2-300096*b*c+14256*b+486*c^10-6156*c^9+29700*c^8-11556*c^7-263349*c^6+636768*c^5-502617*c^4+119256*c^3-6512*c^2+10056*c-600) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 c) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
