import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [1, 12, 36, 18]
private theorem avoid0 : Five.Avoid P0 5 := by decide +kernel

private def P1 : Five.Co := [10816, 79040, -84188, -732096, 1487991, -785052, -110079, 183870, -25056, -9234, 1944]
private theorem avoid1 : Five.Avoid P1 11 := by decide +kernel

theorem dropZ001s13311 {a b c d : Rat}
    (e0 : 6*a^2+6*a*b+12*a+6*b+4=0)
    (e1 : -3*a^2-6*a*b-6*a+6*b-3*c^2+6*c-3=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c-3*d^2+6*d-3=0)
    (e3 : 6*c*d-6*c+6*d^2-12*d+4=0)
    : False := by
  have g0 : 36*b^3-9*b^2*c^2+18*b^2*c+138*b^2-72*b*c^2+144*b*c-24*b+9*c^4-36*c^3+42*c^2-12*c+1=0 := by
    apply combine e0 e1 2
      (3*a*b+6*b^2+15*b-3*c^2+6*c-1)
      (6*a*b+6*b^2+30*b-6*c^2+12*c-2) (by decide)
    grind
  have g1 : 36*b^2*c^2-72*b^2*c+36*b^2+54*b*c^3-198*b*c^2+132*b*c+12*b+18*c^4-108*c^3+132*c^2+24*c+1=0 := by
    apply combine e2 e3 2
      (12*b*c-12*b+12*c^2+6*c*d-30*c-2)
      (6*b*c-6*b+9*c^2+3*c*d-15*c-1) (by decide)
    grind
  have g2 : 34992*c^13-96228*c^12-760104*c^11+2298780*c^10+4327992*c^9-15912396*c^8-2615112*c^7+30859245*c^6-10800000*c^5-8905209*c^4+1297776*c^3+1253668*c^2+208832*c+10816=0 := by
    apply combine g0 g1 1
      (-1944*b*c^9+20088*b*c^8-44928*b*c^7-85968*b*c^6+495144*b*c^5-806904*b*c^4+606384*b*c^3-188640*b*c^2-2880*b*c+9648*b-972*c^10+18144*c^9-73656*c^8-216*c^7+576144*c^6-1306512*c^5+1178568*c^4-383952*c^3-39132*c^2+28728*c+2856)
      (1944*b^2*c^7-16200*b^2*c^6+10584*b^2*c^5+123336*b^2*c^4-259056*b^2*c^3+165456*b^2*c^2-16416*b^2*c-9648*b^2-486*b*c^9+3078*b*c^8+9666*b*c^7-98226*b*c^6+65052*b*c^5+565956*b*c^4-1098384*b*c^3+644880*b*c^2-54912*b*c-36624*b+486*c^10-6156*c^9+29538*c^8-10692*c^7-249363*c^6+539568*c^5-348033*c^4+124512*c^3-93200*c^2+23336*c+7960) (by decide)
    grind
  apply stop g2 (nz (Five.noRoot (by decide) avoid0 c) (Five.noRoot (by decide) avoid1 c)) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0,P1]
  grind

end Branch69
