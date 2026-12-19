import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [88, -70, -227, 228, 30, -54, 9]
private theorem avoid0 : Five.Avoid P0 13 := by decide +kernel

theorem dropY110s4212 {h u v : Rat}
    (e0 : -3*h^2+12*u-11=0)
    (e1 : -6*h*v+6*v^2+6*v-4=0)
    (e2 : 6*h^2-6*h*u+6*h-3*v^2-2=0)
    : False := by
  have g0 : 3*h^3-12*h^2-h+6*v^2+4=0 := by
    apply combine e0 e2 1
      (-h)
      (-2) (by decide)
    grind
  have g2 : 9*h^6-54*h^5+30*h^4+228*h^3-227*h^2-70*h+88=0 := by
    apply combine g0 e1 1
      (3*h^3-6*h^2-6*h*v-13*h+6*v+14)
      (-3*h^3+12*h^2+6*h*v+h-6*v-8) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 h) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
