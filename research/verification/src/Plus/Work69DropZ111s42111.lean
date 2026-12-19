import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [3675, -44100, 178946, -261866, -72718, 598224, -521256, -68952, 360180, -226944, 61848, -7128, 216]
private theorem avoid0 : Five.Avoid P0 11 := by decide +kernel

theorem dropZ111s42111 {a b c d : Rat}
    (e0 : 12*a-3*b^2+6*b-2=0)
    (e1 : -6*a*b-6*a+6*b-3*c^2+6*c-1=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c-3*d^2+6*d+1=0)
    (e3 : 6*c*d-6*c+6*d^2-12*d+4=0)
    : False := by
  have g0 : 3*b^3-3*b^2-16*b+6*c^2-12*c+4=0 := by
    apply combine e0 e1 1
      (-b-1)
      (-2) (by decide)
    grind
  have g1 : 12*b^2*c^2-24*b^2*c+12*b^2+18*b*c^3-66*b*c^2+60*b*c-12*b+6*c^4-36*c^3+56*c^2-24*c+3=0 := by
    apply combine e2 e3 2
      (4*b*c-4*b+4*c^2+2*c*d-10*c+2)
      (2*b*c-2*b+3*c^2+c*d-5*c+1) (by decide)
    grind
  have g2 : 216*c^12-7128*c^11+61848*c^10-226944*c^9+360180*c^8-68952*c^7-521256*c^6+598224*c^5-72718*c^4-261866*c^3+178946*c^2-44100*c+3675=0 := by
    apply combine g0 g1 1
      (-1008*b*c^8+8352*b*c^7-25344*b*c^6+32448*b*c^5-4896*b*c^4-33888*b*c^3+39552*b*c^2-18432*b*c+3216*b-1080*c^9+11448*c^8-45720*c^7+84648*c^6-59520*c^5-35424*c^4+94992*c^3-68496*c^2+21600*c-2448)
      (252*b^2*c^6-1584*b^2*c^5+2916*b^2*c^4-696*b^2*c^3-3084*b^2*c^2+3000*b^2*c-804*b^2-108*b*c^7+432*b*c^6+144*b*c^5-2388*b*c^4+2706*b*c^3+366*b*c^2-1764*b*c+612*b+36*c^8+108*c^7-2988*c^6+12720*c^5-19068*c^4+2670*c^3+19438*c^2-17380*c+4489) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 c) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
