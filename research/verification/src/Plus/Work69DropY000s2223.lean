import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [-8, 1, 12]
private theorem avoid0 : Five.Avoid P0 13 := by decide +kernel

private def P1 : Five.Co := [-4, 24, -3, -36, 9]
private theorem avoid1 : Five.Avoid P1 13 := by decide +kernel

theorem dropY000s2223 {h u v : Rat}
    (e0 : -6*h*u+6*u^2+6*u-4=0)
    (e1 : -6*h*v+6*v^2+6*v-4=0)
    (e2 : 3*h^2+6*h-3*u^2-3*v^2-4=0)
    : False := by
  have g0 : 12*h^3-3*h^2*v^2+13*h^2-18*h*v^2-38*h+3*v^4+15*v^2+16=0 := by
    apply combine e0 e2 2
      (h^2+h*u+2*h-u-v^2-2)
      (2*h*u+8*h-2*u-2*v^2-6) (by decide)
    grind
  have g2 : 108*v^6-423*v^5-144*v^4+573*v^3-196*v+32=0 := by
    apply combine g0 e1 2
      (-18*v^3)
      (-36*h^2*v^2+9*h*v^4-36*h*v^3-75*h*v^2+24*h*v+9*v^5+27*v^4-117*v^3+87*v^2+74*v-16) (by decide)
    grind
  apply stop g2 (nz (Five.noRoot (by decide) avoid0 v) (Five.noRoot (by decide) avoid1 v)) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0,P1]
  grind

end Branch69
