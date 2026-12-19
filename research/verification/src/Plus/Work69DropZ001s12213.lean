import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [1, -12, 30, 18]
private theorem avoid0 : Five.Avoid P0 11 := by decide +kernel

private def P1 : Five.Co := [12100, -194040, 1070784, -2465892, 2556819, -973188, -182601, 217566, -28782, -9234, 1944]
private theorem avoid1 : Five.Avoid P1 7 := by decide +kernel

theorem dropZ001s12213 {a b c d : Rat}
    (e0 : 6*a^2+6*a*b+12*a+6*b+4=0)
    (e1 : -3*a^2-6*a*b-6*a+6*b-3*c^2+6*c-1=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c-3*d^2+6*d-1=0)
    (e3 : 6*c*d-6*c+6*d^2-12*d+4=0)
    : False := by
  have g0 : 36*b^3-9*b^2*c^2+18*b^2*c+144*b^2-72*b*c^2+144*b*c+24*b+9*c^4-36*c^3+30*c^2+12*c+1=0 := by
    apply combine e0 e1 2
      (3*a*b+6*b^2+15*b-3*c^2+6*c+1)
      (6*a*b+6*b^2+30*b-6*c^2+12*c+2) (by decide)
    grind
  have g1 : 36*b^2*c^2-72*b^2*c+36*b^2+54*b*c^3-198*b*c^2+156*b*c-12*b+18*c^4-108*c^3+150*c^2-24*c+1=0 := by
    apply combine e2 e3 2
      (12*b*c-12*b+12*c^2+6*c*d-30*c+2)
      (6*b*c-6*b+9*c^2+3*c*d-15*c+1) (by decide)
    grind
  have g2 : 34992*c^13-107892*c^12-818424*c^11+3165480*c^10+3576312*c^9-25634988*c^8+19235880*c^7+43814169*c^6-86357664*c^5+60778323*c^4-20918700*c^3+3762264*c^2-339240*c+12100=0 := by
    apply combine g0 g1 1
      (-1944*b*c^9+20088*b*c^8-44496*b*c^7-104544*b*c^6+614952*b*c^5-1129464*b*c^4+1054944*b*c^3-527472*b*c^2+128736*b*c-10800*b-972*c^10+18144*c^9-75816*c^8+1080*c^7+681840*c^6-1824048*c^5+2208096*c^4-1398624*c^3+450900*c^2-63720*c+3120)
      (1944*b^2*c^7-16200*b^2*c^6+10152*b^2*c^5+141048*b^2*c^4-343008*b^2*c^3+302400*b^2*c^2-107136*b^2*c+10800*b^2-486*b*c^9+3078*b*c^8+10098*b*c^7-104058*b*c^6+79812*b*c^5+651060*b*c^4-1532952*b*c^3+1290744*b*c^2-440976*b*c+43680*b+486*c^10-6156*c^9+28836*c^8-2268*c^7-310725*c^6+715464*c^5-431685*c^4-196860*c^3+296844*c^2-97440*c+8980) (by decide)
    grind
  apply stop g2 (nz (Five.noRoot (by decide) avoid0 c) (Five.noRoot (by decide) avoid1 c)) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0,P1]
  grind

end Branch69
