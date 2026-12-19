import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [4, 264, 6004, 51336, 57130, -701730, 808893, 118770, -473967, 99270, 68643, -20466, -2835, 972]
private theorem avoid0 : Five.Avoid P0 11 := by decide +kernel

theorem dropZ001s13221 {a b c d : Rat}
    (e0 : 6*a^2+6*a*b+12*a+6*b+4=0)
    (e1 : -3*a^2-6*a*b-6*a+6*b-3*c^2+6*c-3=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c-3*d^2+6*d-1=0)
    (e3 : 6*c*d-6*c+6*d^2-12*d+2=0)
    : False := by
  have g0 : 36*b^3-9*b^2*c^2+18*b^2*c+138*b^2-72*b*c^2+144*b*c-24*b+9*c^4-36*c^3+42*c^2-12*c+1=0 := by
    apply combine e0 e1 2
      (3*a*b+6*b^2+15*b-3*c^2+6*c-1)
      (6*a*b+6*b^2+30*b-6*c^2+12*c-2) (by decide)
    grind
  have g1 : 6*b^2*c^2-12*b^2*c+6*b^2+9*b*c^3-33*b*c^2+24*b*c+3*c^4-18*c^3+23*c^2=0 := by
    apply combine e2 e3 4
      (4*b*c-4*b+4*c^2+2*c*d-10*c)
      (2*b*c-2*b+3*c^2+c*d-5*c) (by decide)
    grind
  have g2 : 972*c^13-2835*c^12-20466*c^11+68643*c^10+99270*c^9-473967*c^8+118770*c^7+808893*c^6-701730*c^5+57130*c^4+51336*c^3+6004*c^2+264*c+4=0 := by
    apply combine g0 g1 1
      (-54*b*c^9+558*b*c^8-1260*b*c^7-2424*b*c^6+14466*b*c^5-24834*b*c^4+20544*b*c^3-8148*b*c^2+1056*b*c+96*b-27*c^10+504*c^9-2076*c^8+138*c^7+16515*c^6-40430*c^5+41808*c^4-19612*c^3+2864*c^2+312*c+4)
      (324*b^2*c^7-2700*b^2*c^6+1836*b^2*c^5+20916*b^2*c^4-46800*b^2*c^3+34488*b^2*c^2-7488*b^2*c-576*b^2-81*b*c^9+513*b*c^8+1593*b*c^7-16461*b*c^6+12132*b*c^5+94632*b*c^4-200484*b*c^3+138996*b*c^2-28608*b*c-2232*b+81*c^10-1026*c^9+4932*c^8-1854*c^7-42855*c^6+99240*c^5-74544*c^4+24052*c^3-11026*c^2+4244*c+292) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 c) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
