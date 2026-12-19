import Plus.SeamSum
open Poly
namespace Contact
set_option maxHeartbeats 1400000
/-! Representatives are chosen from the class itself. Thus every test
below depends only on a label, even at composite order. -/
theorem nonempty (n : Nat) (x : Rat) : ∃ a, (fun r => O n (x-r)) a :=
  ⟨x,(O.zero n).change (by grind)⟩
noncomputable def rep (n : Nat) (x : Rat) := Classical.choose (nonempty n x)
theorem difference (n : Nat) (x : Rat) : O n (x-rep n x) := Classical.choose_spec (nonempty n x)

theorem classEq {n : Nat} {x y : Rat} : rep n x=rep n y ↔ O n (x-y) := by
  constructor
  · intro h
    have l := difference n x;rw [h] at l
    exact (l.sub (difference n y)).change (by grind)
  intro h
  have e : (fun a => O n (x-a))=(fun a => O n (y-a)) := by
    funext a
    exact propext (O.shift (h.neg.change (by grind)))
  unfold rep
  have same {P Q : Rat → Prop} (a : ∃ r,P r) (b : ∃ r,Q r) (u : P=Q) :
      Classical.choose a=Classical.choose b := by subst Q;rfl
  exact same (nonempty n x) (nonempty n y) e

inductive Axis | X | Y | Z deriving DecidableEq
def Axis.next : Axis → Axis | .X => .Y | .Y => .Z | .Z => .X
def coord (p : Point) : Axis → Rat | .X => p.x | .Y => p.y | .Z => -p.z
structure Dart where
  a : Point
  b : Point
  dir : Axis

def straight (e : Dart) := coord e.a e.dir=coord e.b e.dir
def inc (e : Dart) := coord e.b e.dir.next-coord e.a e.dir.next
abbrev Support := Axis × Rat
abbrev Corner := Axis × Rat × Rat × Rat
noncomputable def label (n : Nat) (e : Dart) : Support := (e.dir,rep n (coord e.a e.dir))
noncomputable def corner (n : Nat) (d : Axis) (a : Point) : Corner :=
  (d,rep n a.x,rep n a.y,rep n (-a.z))
def correction : Corner → Rat
  | (.X,_,_,_) => 0
  | (.Y,a,b,_) => 2*a*b+b^2
  | (.Z,a,_,c) => -(2*c*a+a^2)

noncomputable def localF (n : Nat) (p : Point) (d : Axis) :=
  (coord p d-2*rep n (coord p d))*coord p d.next
noncomputable def residual (n : Nat) (p : Point) (d : Axis) :=
  localF n p d-localF n p .X-correction (corner n d p)

theorem integralResidual (n : Nat) (p : Point) (d : Axis) : O n (residual n p d) := by
  have x := difference n p.x;have y := difference n p.y;have z := difference n (-p.z)
  cases d with
  | X => exact (O.zero n).change (by simp only [residual,corner,correction];grind)
  | Y =>
    let u := x.mul y
    apply ((u.add u).add y.sq).neg.change
    simp only [residual,localF,corner,correction,coord,Axis.next,Point.z];grind
  | Z =>
    let u := z.mul x
    apply ((u.add u).add x.sq).change
    simp only [residual,localF,corner,correction,coord,Axis.next,Point.z];grind

theorem orient (n : Nat) (e : Dart) (w : straight e) :
    det e.a e.b-2*(label n e).2*inc e=
      localF n e.b e.dir-localF n e.a e.dir := by
  have q : det e.a e.b=coord e.a e.dir*inc e := by
    unfold straight at w
    unfold inc det
    cases d : e.dir <;> rw [d] at w <;> simp only [coord,Axis.next,Point.z] at w ⊢
    · rw [w];grind
    · rw [w];grind
    · have h := congrArg (fun t : Rat => t*e.a.x) w;dsimp only at h;grind
  unfold localF label
  rw [q,←w];unfold inc;dsimp only;grind
end Contact
