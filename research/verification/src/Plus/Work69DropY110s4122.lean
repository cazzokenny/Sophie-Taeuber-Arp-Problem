import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [-1, 0, 3]
private theorem avoid0 : Five.Avoid P0 5 := by decide +kernel

private def P1 : Five.Co := [1, 3, -54, 9, 9]
private theorem avoid1 : Five.Avoid P1 5 := by decide +kernel

theorem dropY110s4122 {h u v : Rat}
    (e0 : -3*h^2+12*u-11=0)
    (e1 : -6*h*v+6*v^2+6*v-2=0)
    (e2 : 6*h^2-6*h*u+6*h-3*v^2-4=0)
    : False := by
  have g0 : 3*h^3-12*h^2-h+6*v^2+8=0 := by
    apply combine e0 e2 1
      (-h)
      (-2) (by decide)
    grind
  have g2 : -27*v^6-27*v^5+171*v^4-57*v^2+3*v+1=0 := by
    apply combine g0 e1 2
      (-18*v^3)
      (-9*h^2*v^2-9*h*v^3+27*h*v^2+3*h*v-9*v^4+18*v^3+36*v^2-6*v-1) (by decide)
    grind
  apply stop g2 (nz (Five.noRoot (by decide) avoid0 v) (Five.noRoot (by decide) avoid1 v)) (-1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0,P1]
  grind

end Branch69
