import Plus.NarGeometry
namespace Lattice15
open Poly
set_option maxHeartbeats 2000000
variable {w h a b r : Int}

theorem splitX (x y : Int) (l : 0<a) (t : a<w) :
    Covers (rect x y w h) [rect x y a h,rect (x+a) y (w-a) h] := by
  intro q;have := q.low;have := q.high
  simp only [mass,Box.ind,Box.has,rect]
  grind

theorem splitY (x y : Int) (l : 0<a) (t : a<h) (g : 0<w) :
    Covers (rect x y w h) [rect x y w a,rect x (y+a) w (h-a)] := by
  intro q;have := q.low;have := q.high
  simp only [mass,Box.ind,Box.has,rect]
  grind

theorem splitLeg (x y : Int) (t : w<r-h) (g : 0<w) (l : 0<h) :
    Covers (trap x y w r) [rect x y w h,trap x (y+h) w (r-h)] := by
  intro q;have := q.low;have := q.high
  simp only [mass,Box.ind,Box.has,rect,trap]
  grind

theorem splitTip (x y : Int) (s : 0<a) (t : a<w) (g : 0<b) (d : a+b<h) :
    Covers (rect x y w h) [rect (x+a) y (w-a) b,trap x y a (a+b),pent x y w h a b] := by
  intro q;have := q.low;have := q.high
  simp only [mass,Box.ind,Box.has,rect,trap,pent]
  grind
end Lattice15
