import Plus.StepDynamics
open Poly Peel Gaps05 Density05 Guill05
namespace Curve05
set_option maxHeartbeats 1400000

inductive Point (A B : Rat) where
  | infinity
  | affine (X Y : Rat) (onCurve : On A B X Y)

variable {A B : Rat}
def xread : Point A B → Rat
  | .infinity => 0
  | .affine x _ _ => x

/-- The exact laws used from a chord and tangent group. Existence of
this operation is not assumed anywhere in the elementary descent. -/
structure Law (A B : Rat) where
  add : Point A B → Point A B → Point A B
  assoc : ∀ a b c, add (add a b) c = add a (add b c)
  lzero : ∀ a, add .infinity a=a
  rzero : ∀ a, add a .infinity=a
  vertical : ∀ X (e : On A B X 0), add (.affine X 0 e) (.affine X 0 e)=.infinity
  slopeRule : ∀ X Y (e : On A B X Y), Y≠0 →
    xread (add (.affine X Y e) (.affine X Y e))=tangent A B X Y

namespace Law
variable (L : Law A B) (P : Point A B)
def times : Nat → Point A B
  | 0 => .infinity
  | n+1 => L.add (times n) P

theorem timesAdd (m n : Nat) :
    L.times P (m+n)=L.add (L.times P m) (L.times P n) := by
  induction n with
  | zero => simp [times,L.rzero]
  | succ n ih => rw [←Nat.add_assoc,times,ih,times,L.assoc]

theorem readDouble : xread (L.add P P)=twice A B (xread P) := by
  cases P with
  | infinity => rw [L.lzero];simp [twice,xread,Rat.div_def]
  | affine x y e =>
    by_cases d : y=0
    · subst y
      unfold On at e
      rw [L.vertical];simp only [xread,twice,←e,show (4:Rat)*0^2=0 by grind];simp [Rat.div_def]
    exact (L.slopeRule x y e d).trans (double e d).1

theorem dyadic (n : Nat) : xread (L.times P (2^n))=iter A B (xread P) n := by
  induction n with
  | zero => simp [times,iter,L.lzero]
  | succ n ih => rw [Nat.pow_succ,Nat.mul_two,L.timesAdd,L.readDouble,ih,iter]

def FiniteOrder := ∃ n, 0<n ∧ L.times P n=.infinity

theorem periodic (a : L.FiniteOrder P) : Repeats A B (xread P) := by
  obtain ⟨m,l,e⟩ := a
  have skip (k r : Nat) : L.times P (r+m*k)=L.times P r := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,L.timesAdd,ih,e,L.rzero]
  have rem (n : Nat) : L.times P (n%m)=L.times P n := by
    have h := skip (n/m) (n%m)
    rwa [Nat.mod_add_div,eq_comm] at h
  apply Classical.byContradiction
  intro never
  have inj (i j : Nat) (u : 2^i%m=2^j%m) (v : i<j) : False := by
    have g : L.times P (2^i)=L.times P (2^j) := by rw [←rem (2^i),u,rem]
    apply never
    refine ⟨i,j-i,by omega,?_⟩
    rw [show i+(j-i)=j by omega,←L.dyadic,←L.dyadic,g]
  have b (i : Nat) := Nat.mod_lt (2^i) l
  exact Zig.pigeon (f:=fun i => 2^i%m) (q:=m+1) (fun i _ => Nat.lt_succ_of_lt (b i))
    (fun i j _ _ d => by
      exact Nat.le_antisymm (Nat.le_of_not_gt (inj j i d.symm)) (Nat.le_of_not_gt (inj i j d)))
    (Nat.lt_succ_self m) (fun i _ => Nat.ne_of_lt (b i))

theorem two (x : Rat) (e : On A B x 0) : L.FiniteOrder (.affine x 0 e) :=
  ⟨2,by decide,by simp [times,L.lzero,L.vertical]⟩
end Law
end Curve05
