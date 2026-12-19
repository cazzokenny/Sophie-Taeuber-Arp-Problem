import Plus.Ring65Samples
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

open Shape


structure Charges where
  center : Int
  bottom : Int
  right : Int
  top : Int
  left : Int

def evaluateFive (t : Shape) (z : Flags) (s a b c d : Int) : Charges :=
  match t with
  | P1 =>
    let h0 := sq z.p (a)
    let h1 := sq z.q (b)
    let h2 := sq z.r (c)
    let h3 := sq z.t (d)
    ⟨(2*a*b - 2*a*d - 2*b*c + 2*c*d),
     (2*b*c + 2*b*s + 2*c*s + h1 + h2 + s^2),
     (-2*c*d - 2*c*s - d^2 + 2*d*s - h2 + h3 + 2*s^2),
     (a^2 + 2*a*d - 2*a*s + d^2 - 2*d*s - h0 - h3 + s^2),
     (-a^2 - 2*a*b + 2*a*s - 2*b*s + h0 - h1 + 2*s^2)⟩
  | P2 =>
    let h1 := sq z.p (b)
    let h2 := sq z.q (c)
    let h3 := sq z.r (d)
    let h5 := sq z.t (a + d)
    ⟨(2*a*b - 2*a*d - 2*b*c + 2*c*d),
     (2*b*c + 2*b*s + 2*c*s + h1 + h2 + s^2),
     (-2*c*d - 2*c*s - d^2 + 2*d*s - h2 + h3 + 2*s^2),
     (2*a*d - 2*a*s + 2*d^2 - 4*d*s - h3 - h5 + 2*s^2),
     (-2*a*b + 2*a*s - 2*b*s - d^2 + 2*d*s - h1 + h5 + s^2)⟩
  | P3 =>
    let h1 := sq z.p (b)
    let h3 := sq z.q (d)
    let h5 := sq z.r (a + d)
    let h7 := sq z.t (b + c)
    ⟨(2*a*b - 2*a*d - 2*b*c + 2*c*d),
     (4*b*s - c^2 + 2*c*s + h1 + h7 + 2*s^2),
     (2*b*c - 2*b*s + c^2 - 2*c*d - 2*c*s - d^2 + 2*d*s + h3 - h7 + s^2),
     (2*a*d - 2*a*s + 2*d^2 - 4*d*s - h3 - h5 + 2*s^2),
     (-2*a*b + 2*a*s - 2*b*s - d^2 + 2*d*s - h1 + h5 + s^2)⟩
  | T1 =>
    let h0 := sq z.p (a)
    let h1 := sq z.q (b)
    let h3 := sq z.r (d)
    let h6 := sq z.t (c + d)
    ⟨(2*a*b - 2*a*d + b^2 - 2*b*c - 2*b*d + 2*c*d + d^2),
     (-b^2 + 2*b*c + 2*b*d + 2*b*s - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s + h1 + h6 + 2*s^2),
     (c^2 - 2*c*s - d^2 + h3 - h6 + s^2),
     (a^2 + 2*a*d - 2*a*s + d^2 - 2*d*s - h0 - h3 + s^2),
     (-a^2 - 2*a*b + 2*a*s - 2*b*s + h0 - h1 + 2*s^2)⟩
  | T2 =>
    let h1 := sq z.p (b)
    let h3 := sq z.q (d)
    let h5 := sq z.r (a + d)
    let h6 := sq z.t (c + d)
    ⟨(2*a*b - 2*a*d + b^2 - 2*b*c - 2*b*d + 2*c*d + d^2),
     (-b^2 + 2*b*c + 2*b*d + 2*b*s - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s + h1 + h6 + 2*s^2),
     (c^2 - 2*c*s - d^2 + h3 - h6 + s^2),
     (2*a*d - 2*a*s + 2*d^2 - 4*d*s - h3 - h5 + 2*s^2),
     (-2*a*b + 2*a*s - 2*b*s - d^2 + 2*d*s - h1 + h5 + s^2)⟩
  | T3 =>
    let h0 := sq z.p (a)
    let h1 := sq z.q (b)
    let h2 := sq z.r (c)
    let h6 := sq z.t (c + d)
    ⟨(2*a*b - 2*a*d + b^2 - 2*b*c - 2*b*d + 2*c*d + d^2),
     (-b^2 + 2*b*c + 2*b*d + 2*b*s - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s + h1 + h6 + 2*s^2),
     (2*c^2 + 2*c*d - 4*c*s - 2*d*s - h2 - h6 + 2*s^2),
     (a^2 + 2*a*d - 2*a*s - c^2 - 2*c*d + 2*c*s - h0 + h2),
     (-a^2 - 2*a*b + 2*a*s - 2*b*s + h0 - h1 + 2*s^2)⟩
  | T4 =>
    let h1 := sq z.p (b)
    let h2 := sq z.q (c)
    let h5 := sq z.r (a + d)
    let h6 := sq z.t (c + d)
    ⟨(2*a*b - 2*a*d + b^2 - 2*b*c - 2*b*d + 2*c*d + d^2),
     (-b^2 + 2*b*c + 2*b*d + 2*b*s - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s + h1 + h6 + 2*s^2),
     (2*c^2 + 2*c*d - 4*c*s - 2*d*s - h2 - h6 + 2*s^2),
     (2*a*d - 2*a*s - c^2 - 2*c*d + 2*c*s + d^2 - 2*d*s + h2 - h5 + s^2),
     (-2*a*b + 2*a*s - 2*b*s - d^2 + 2*d*s - h1 + h5 + s^2)⟩
  | T5 =>
    let h0 := sq z.p (a)
    let h2 := sq z.q (c)
    let h5 := sq z.r (a + d)
    let h6 := sq z.t (c + d)
    ⟨(2*a*b - 2*a*d + b^2 - 2*b*c - 2*b*d + 2*c*d + d^2),
     (-2*a*b - 2*a*s - b^2 + 2*b*c + 2*b*d - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s - h0 + h6 + s^2),
     (2*c^2 + 2*c*d - 4*c*s - 2*d*s - h2 - h6 + 2*s^2),
     (2*a*d - 2*a*s - c^2 - 2*c*d + 2*c*s + d^2 - 2*d*s + h2 - h5 + s^2),
     (4*a*s - d^2 + 2*d*s + h0 + h5 + 2*s^2)⟩

def Charges.balance (q : Charges) (s : Int) (k : Nat) :=
  Balance s k q.center q.bottom q.right q.top q.left

def Charges.assign (q : Charges) (s : Int) (k : Nat) (w : Five) :=
  Fee s k w.center q.center ∧ Fee s k w.bottom q.bottom ∧
    Fee s k w.right q.right ∧ Fee s k w.top q.top ∧ Fee s k w.left q.left

variable {t : Shape} {mask : Flags} {a b c d : Int}

theorem fiveEq : equations k t mask s a b c d ↔ (evaluateFive t mask s a b c d).balance s k := by
  cases t <;> exact Iff.rfl

theorem extractOrder (e : equations k t mask s a b c d) :
    ∃w∈orders k,(evaluateFive t mask s a b c d).assign s k w := by
  have h := fiveEq.mp e
  exact Balance.orders h

theorem amount (t : Shape) (z : Flags) (s a b c d : Int) :
    (evaluateFive t z s a b c d).center=(2*(c-a)+delta t*(d-b))*(d-b) := by
  cases t <;> simp [delta,axis,evaluateFive] <;> grind

theorem projectedCenter (t : Shape) (z : Flags) (i k : Nat) (m n X Y : Int) :
    (k:Int)*(evaluateFive t z (sideH k m n) X Y
       (rightH k t i m n X) (topH k m Y)).center=6*i*(sideH k m n)^2 := by
  rw [amount]
  unfold sideH rightH topH;grind

theorem firstWeight {i k : Nat} {m n X Y : Int} {w : Five}
    (e : (evaluateFive t mask (sideH k m n) X Y
       (rightH k t i m n X) (topH k m Y)).assign (sideH k m n) k w)
    (p : 0<sideH k m n) : w.center=i := by
  have q := (e.1.2.2).symm.trans (projectedCenter t mask i k m n X Y)
  have u : (sideH k m n)^2 ≠ 0 := by
    rw [Int.pow_succ,Int.pow_one];exact Int.mul_ne_zero (by omega) (by omega)
  have := Int.eq_of_mul_eq_mul_right u q;omega
#print axioms extractOrder
#print axioms firstWeight
end Ring65
