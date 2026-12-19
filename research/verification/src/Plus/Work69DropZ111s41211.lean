import Plus.Work69Bezout
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def P0 : Five.Co := [38809, -763572, 4921248, -11922462, 7317306, 13095000, -20513088, 5028480, 7110180, -5727024, 1652400, -192456, 5832]
private theorem avoid0 : Five.Avoid P0 5 := by decide +kernel

theorem dropZ111s41211 {a b c d : Rat}
    (e0 : 12*a-3*b^2+6*b-2=0)
    (e1 : -6*a*b-6*a+6*b-3*c^2+6*c+1=0)
    (e2 : 6*b*c-6*b+3*c^2-6*c*d-6*c-3*d^2+6*d-1=0)
    (e3 : 6*c*d-6*c+6*d^2-12*d+4=0)
    : False := by
  have g0 : 3*b^3-3*b^2-16*b+6*c^2-12*c=0 := by
    apply combine e0 e1 1
      (-b-1)
      (-2) (by decide)
    grind
  have g1 : 36*b^2*c^2-72*b^2*c+36*b^2+54*b*c^3-198*b*c^2+156*b*c-12*b+18*c^4-108*c^3+150*c^2-24*c+1=0 := by
    apply combine e2 e3 2
      (12*b*c-12*b+12*c^2+6*c*d-30*c+2)
      (6*b*c-6*b+9*c^2+3*c*d-15*c+1) (by decide)
    grind
  have g2 : 5832*c^12-192456*c^11+1652400*c^10-5727024*c^9+7110180*c^8+5028480*c^7-20513088*c^6+13095000*c^5+7317306*c^4-11922462*c^3+4921248*c^2-763572*c+38809=0 := by
    apply combine g0 g1 1
      (-27216*b*c^8+225504*b*c^7-660960*b*c^6+730944*b*c^5+215136*b*c^4-1319328*b*c^3+1298592*b*c^2-549504*b*c+86832*b-29160*c^9+309096*c^8-1198152*c^7+1992600*c^6-743040*c^5-2115936*c^4+3206448*c^3-1826064*c^2+432864*c-28656)
      (2268*b^2*c^6-14256*b^2*c^5+24300*b^2*c^4+1944*b^2*c^3-38340*b^2*c^2+31320*b^2*c-7236*b^2-972*b*c^7+3888*b*c^6+2700*b*c^5-26352*b*c^4+25578*b*c^3+13590*b*c^2-25644*b*c+7212*b+324*c^8+972*c^7-27540*c^6+114372*c^5-150948*c^4-40122*c^3+241530*c^2-176028*c+38809) (by decide)
    grind
  apply stop g2 (Five.noRoot (by decide) avoid0 c) (1) (by decide)
  simp only [Five.val,Rat.intCast_ofNat,Rat.intCast_neg,P0]
  grind

end Branch69
