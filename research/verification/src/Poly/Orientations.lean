import Std
open Std Lean.Grind
namespace Orientation
abbrev Pt := Int × Int
def det (u v : Pt) := u.1*v.2-u.2*v.1
def sub (u v : Pt) : Pt := (u.1-v.1,u.2-v.2)
def tri (a b c : Pt) := det (sub b a) (sub c a)
def quad (a b c d : Pt) (n : Int) : Bool :=
  decide (0 < tri a b c ∧ 0 < tri b c d ∧ 0 < tri c d a ∧ 0 < tri d a b ∧
    tri a b c + tri c d a = n)
def sep : List Pt → Bool
 | [] => true
 | x::xs => xs.all (fun y => det x y != 0) && sep xs
def along (a b : Pt) (t : Int) : Pt :=
  (a.1+t*(b.1-a.1),a.2+t*(b.2-a.2))
theorem geometry :
  let a : Pt := (1,5)
  let b : Pt := (3,4)
  let c : Pt := (2,9)
  let i := along a b 5
  let j := along b c 2
  let k := along c a 2
  i = (11,0) ∧ j = (1,14) ∧ k = (0,1) ∧
  sep [(1,0),(-1,1),(0,-1),sub b a,sub c b,sub a c] = true ∧
  tri a b c = 9 ∧ quad i (15,0) j b 128 = true ∧
  quad j (0,15) k c 32 = true ∧ quad k (0,0) i a 56 = true ∧
  9+128+32+56 = tri (15,0) (0,15) (0,0) := by decide +kernel

variable {R : Type} [CommRing R]
def wedge (x y a b : R) := x*b-y*a
theorem corner0 (a b t q : R) (h : 9*t = wedge (a-b) b 2 (-1))
    (e : q = a*b+t*wedge (a-b) b (-1) 5) :
    9*q = (2*b-a)*(5*a+2*b) := by unfold wedge at *; grind
theorem corner1 (a b t q : R) (h : 9*t = wedge (-a) (a-b) (-1) 5)
    (e : q = a*b+t*wedge (-a) (a-b) (-1) (-4)) :
    9*q = (b-2*a)*(10*a+b) := by unfold wedge at *; grind
theorem corner2 (a b t q : R) (h : 9*t = wedge b (-a) (-1) (-4))
    (e : q = a*b+t*wedge b (-a) 2 (-1)) :
    9*q = 2*(a+b)*(2*b-a) := by unfold wedge at *; grind
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem forbidden (a b c d e f H : R) (i : a+f = H) (j : c+b = H) (k : e+d = H) :
    ¬(2*b-a < 0 ∧ 0 < d-2*c ∧ 0 < e+f) ∧
    ¬(0 < 2*b-a ∧ d-2*c < 0 ∧ e+f < 0) := by grind
#print axioms geometry
#print axioms corner0
#print axioms corner1
#print axioms corner2
#print axioms forbidden
end Orientation
