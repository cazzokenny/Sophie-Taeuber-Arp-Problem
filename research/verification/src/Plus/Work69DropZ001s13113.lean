import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [12544, -206976, 1389956, -4872160, 9418399, -9364384, 2735149, 2937240, -2524692, 225720, 341532, -82728, -11988, 3888]
private theorem avoid0 : Five.Avoid P0 11 := by decide +kernel

theorem dropZ001s13113 {a b c d : Rat}
    (e0 : 6*a^2+6*a*b+12*a+6*b+4=0)
    (e1 : -3*a^2-6*a*b-6*a+6*b-3*c^2+6*c-3=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c-3*d^2+6*d+1=0)
    (e3 : 6*c*d-6*c+6*d^2-12*d+4=0)
    : False := by
  have g0 : 36*b^3-9*b^2*c^2+18*b^2*c+138*b^2-72*b*c^2+144*b*c-24*b+9*c^4-36*c^3+42*c^2-12*c+1=0 := by
    apply combine e0 e1 2
      (3*a*b+6*b^2+15*b-3*c^2+6*c-1)
      (6*a*b+6*b^2+30*b-6*c^2+12*c-2) (by decide)
    grind
  have g1 : 12*b^2*c^2-24*b^2*c+12*b^2+18*b*c^3-66*b*c^2+60*b*c-12*b+6*c^4-36*c^3+56*c^2-24*c+3=0 := by
    apply combine e2 e3 2
      (4*b*c-4*b+4*c^2+2*c*d-10*c+2)
      (2*b*c-2*b+3*c^2+c*d-5*c+1) (by decide)
    grind
  have g2 : 3888*c^13-11988*c^12-82728*c^11+341532*c^10+225720*c^9-2524692*c^8+2937240*c^7+2735149*c^6-9364384*c^5+9418399*c^4-4872160*c^3+1389956*c^2-206976*c+12544=0 := by
    apply combine g0 g1 1
      (-216*b*c^9+2232*b*c^8-5184*b*c^7-9936*b*c^6+65640*b*c^5-127800*b*c^4+128112*b*c^3-70752*b*c^2+20160*b*c-2256*b-108*c^10+2016*c^9-8616*c^8+2568*c^7+68720*c^6-203728*c^5+276888*c^4-207216*c^3+86404*c^2-18504*c+1576)
      (648*b^2*c^7-5400*b^2*c^6+4104*b^2*c^5+43416*b^2*c^4-114192*b^2*c^3+111600*b^2*c^2-46944*b^2*c+6768*b^2-162*b*c^9+1026*b*c^8+3078*b*c^7-33462*b*c^6+31140*b*c^5+193692*b*c^4-508080*b*c^3+482544*b*c^2-197760*b*c+27984*b+162*c^10-2052*c^9+9954*c^8-4140*c^7-92421*c^6+244944*c^5-222227*c^4+37680*c^3+52016*c^2-27272*c+3656) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 c) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
