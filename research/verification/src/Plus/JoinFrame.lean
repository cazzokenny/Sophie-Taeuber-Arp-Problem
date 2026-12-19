import Plus.CutTheorem
import Plus.RectBoard
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
open Cut20
namespace Join20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}

variable {N : Nat} {top : Bool} {d : Box}


/-- No primality requirement on p+2 is needed to straighten the arms. -/
structure Assembly (p N : Nat) (s k t : Int) (ps : List Box) : Prop where
  grid : EqualGrid s p ps
  lower : 3≤N
  size : 0<p
  ratio : (p:Int)*(s-k)=3*N*s
  gap : 0<k
  start : 0≤t
  stop : t+k≤s
  loc : ∀ q∈ps,(¬moves q ∧ Core s k t q) ∨ Arm s k t q

def band (q : Box) : Bool := decide (0≤q.c)
def takePart (top : Bool) (q : Box) := decide (moves q) && (band q == top)
def left (s k t : Int) (q : Box) : Int :=
  let j := if alongX q then q.a else q.e
  if j<t-s then j+s else j-k
def base (s : Int) (q : Box) := if 0≤q.c then q.c else q.c+s
def hits (s k t : Int) (q : Box) (x y : Int) :=
  left s k t q≤x ∧ x<left s k t q+breadth q ∧ base s q≤y ∧ y<base s q+(q.d-q.c)

theorem taken : takePart top q=true ↔ moves q ∧ band q=top := by simp [takePart]

variable (J : Assembly p N s k t ps)
include J

theorem wide : 0<s-k := by
  have a := J.grid.side;have b := J.lower;have c := J.size
  have r := Int.mul_pos (show (0:Int)<3*N by omega) a
  rw [←J.ratio] at r
  exact Int.pos_of_mul_pos_right r (by omega)

theorem fitsFrame (h : q∈ps) (v : moves q) :
    0≤left s k t q ∧ left s k t q<left s k t q+breadth q ∧
    left s k t q+breadth q≤s-k ∧ 0≤base s q ∧ base s q<base s q+(q.d-q.c) ∧
    base s q+(q.d-q.c)≤s := by
  have l := J.start;have r := J.stop
  have b := limits J.grid h
  have y := J.grid.ok _ h
  have w := (Rail20.separate y).1
  unfold Box.ok at y
  have a : Arm s k t q := (J.loc _ h).resolve_left (fun z => z.1 v)
  unfold Arm at a;unfold left breadth base
  grind

theorem normalizedArea (h : q∈ps) (v : moves q) :
    (N:Int)*breadth q*(q.d-q.c)=(s-k)*s := by
  have l := J.size
  have o := J.grid.areas q h
  have b : q.area=2*breadth q*(q.d-q.c) := by
    unfold Box.area breadth;unfold moves alongX alongZ at v
    split <;> rename_i h <;> unfold alongX at h <;> grind
  rw [b] at o
  have f := congrArg (fun x : Int => x*s) J.ratio
  dsimp only at f
  apply Int.eq_of_mul_eq_mul_left (show (p:Int)≠0 by omega)
  have t := congrArg (fun x : Int => x*N) o
  dsimp only at t;grind
end Join20
