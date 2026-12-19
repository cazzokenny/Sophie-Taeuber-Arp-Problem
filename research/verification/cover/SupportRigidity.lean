import TotalWork
import Plus.ContactDrawing

open Poly hiding L R step
open HalfNet hiding start
open HalfNet.D Net45 Dual69 Turn73

namespace Balance93
set_option maxHeartbeats 2800000
variable {s : Int} {ps : List Box} {p q : Box} {v w : V} {d : D}

open ContactOrder hiding delta
open ContactOrder.Normal
variable {u t : Int} {f : Box → Box}

def axisOf : D → Normal
  | E => ny | N => x | L => z | W => y | S => nx | R => nz

theorem asLevel (p : Box) (d : D) : level p (axisOf d)=H p d := by cases d <;> rfl
theorem opposite (d : D) : axisOf (rev d)=opp (axisOf d) := by cases d <;> rfl

def difference (u t : Int) (f : Box → Box) (p : Box) (d : D) := H (f p) d*u-H p d*t

theorem expand (u t : Int) (f : Box → Box) (p : Box) :
    localSum (difference u t f) p=dot6 (len p) (ContactOrder.delta u t p (f p)) := by
  simp only [localSum,difference,dirs,consTot,nilTot,dot6,len,length,ContactOrder.delta,ContactOrder.level,H]
  grind only

theorem translate {a b : Box} (p : translation (ContactOrder.delta u t a b)) :
    move (stretch t a) (b.b*u-a.b*t) (b.d*u-a.d*t)=stretch u b := by
  simp only [translation,ContactOrder.delta,ContactOrder.level,Int.neg_mul] at p
  simp only [move,stretch,Box.mk.injEq]
  omega

def Carries (ps : List Box) (f : Box → Box) :=
  ∀p∈ps,∀q∈ps,p≠q → ∀v d,Flanks p q v d → H (f p) d+H (f q) (rev d)≤0

theorem oppositeLevel (g : Division (hex s) ps) (m : p∈ps) (n : q∈ps)
    (h : p≠q) (a : Flanks p q v d) : H p d+H q (rev d)=0 := by
  have t := separates g m n h a
  cases d <;> simp only [divider,H,rev] at * <;> omega

theorem inward (g : Division (hex s) ps) (i : 0<u)
    (l : ∀p∈ps,∀d,H (f p) d*u≤s*t) (h : Carries ps f) :
    Inward s ps (difference u t f) := by
  constructor
  · intro p m d e
    rw [difference,e]
    exact Int.sub_nonpos_of_le (l _ m d)
  intro p m q n b v d z
  have a := Int.mul_le_mul_of_nonneg_right (h _ m _ n b v d z) (Int.le_of_lt i)
  have e := congrArg (· * t) (oppositeLevel g m n b z)
  simp only [Int.add_mul,Int.zero_mul] at a e
  unfold difference
  omega

/-- Comparison boxes may have different scale. Equality of their
areas after scaling and the oriented contact inequalities force
translation tile by tile. No division hypothesis on the target. -/
theorem rigid (g : Division (hex s) ps) (i : 0<u) (j : 0<t)
    (l : ∀p∈ps,∀d,H (f p) d*u≤s*t)
    (a : ∀p∈ps,(f p).ok ∧ 0<p.area ∧ u^2*(f p).area=t^2*p.area)
    (h : Carries ps f) (m : p∈ps) :
    move (stretch t p) ((f p).b*u-p.b*t) ((f p).d*u-p.d*t)=stretch u (f p) := by
  have r := balance g (inward g i l h)
  have b (x) (w : x∈ps) :=
    localBound j i (g.ok x w) (a x w).1 (a x w).2.1 (a x w).2.2
  have t0 := eachZero (fun x w => by rw [expand];exact (b x w).1) r _ m
  rw [expand] at t0
  exact translate ((b p m).2 t0)

theorem identical (g : Division (hex s) ps)
    (l : ∀p∈ps,∀d,H (f p) d≤s)
    (a : ∀p∈ps,(f p).ok ∧ 0<p.area ∧ (f p).area=p.area)
    (h : Carries ps f) (m : p∈ps) : move p ((f p).b-p.b) ((f p).d-p.d)=f p := by
  have t := rigid g (show (0:Int)<1 by decide) (show (0:Int)<1 by decide)
    (by simpa using l) (by simpa using a) h m
  simpa [stretch] using t

#print axioms rigid
#print axioms identical
end Balance93
