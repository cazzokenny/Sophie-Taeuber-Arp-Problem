import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [60, -30, -203, 180, 42, -54, 9]
private theorem avoid0 : Five.Avoid P0 11 := by decide +kernel

theorem dropY110s5112 {h u v : Rat}
    (e0 : -3*h^2+12*u-13=0)
    (e1 : -6*h*v+6*v^2+6*v-2=0)
    (e2 : 6*h^2-6*h*u+6*h-3*v^2-2=0)
    : False := by
  have g0 : 3*h^3-12*h^2+h+6*v^2+4=0 := by
    apply combine e0 e2 1
      (-h)
      (-2) (by decide)
    grind
  have g2 : 9*h^6-54*h^5+42*h^4+180*h^3-203*h^2-30*h+60=0 := by
    apply combine g0 e1 1
      (3*h^3-6*h^2-6*h*v-11*h+6*v+12)
      (-3*h^3+12*h^2+6*h*v-h-6*v-6) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 h) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
