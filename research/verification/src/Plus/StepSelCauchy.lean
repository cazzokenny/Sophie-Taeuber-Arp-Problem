import Plus.StepSelNear
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000

namespace Arch
variable {f g h u : Stream} {r s x y z : Rat}

theorem Towards.mul (a : Towards f g) (b : Towards h u) :
    Towards (fun n => f n*h n) (fun n => g n*u n) := by
  obtain ⟨A,N,c,k⟩ := a.bound
  obtain ⟨B,M,d,l⟩ := b.rev.bound
  intro e v
  have pos (t : Rat) (w : 0<t) : 0<(e/2)/t := (Rat.lt_div_iff w).mpr (by grind)
  obtain ⟨P,s⟩ := a _ (pos B d)
  obtain ⟨Q,t⟩ := b _ (pos A c)
  refine ⟨N+M+P+Q,fun m n i j => ?_⟩
  have F := k m (by omega)
  have U := l n (by omega)
  have n0 (x : Rat) : x-0=x := by grind
  have x : Near (f m-g n) 0 (e/2/B) := by simpa only [Near,n0] using s m n (by omega) (by omega)
  have y : Near (h m-u n) 0 (e/2/A) := by simpa only [Near,n0] using t m n (by omega) (by omega)
  have L := F.prod y c (pos A c)
  have R := U.prod x d (pos B d)
  have e₁ : A*(e/2/A)=e/2 := by rw [Rat.mul_comm,Rat.div_mul_cancel (by grind)]
  have e₂ : B*(e/2/B)=e/2 := by rw [Rat.mul_comm,Rat.div_mul_cancel (by grind)]
  rw [e₁] at L;rw [e₂] at R
  clear x y s t pos e₁ e₂ F U a b k l c d
  unfold Near at L R ⊢
  have z : f m*h m-g n*u n=f m*(h m-u n)+u n*(f m-g n) := by grind
  rw [z]; grind

structure Sequence where
  val : Stream
  cauchy : Towards val val

def same : Setoid Sequence where
  r a b := Towards a.val b.val
  iseqv := ⟨fun a => a.cauchy,fun a => Towards.rev a,fun a b => Towards.chain a b⟩

def Complete := Quotient same

def constant (x : Rat) : Sequence :=
  ⟨fun _ => x,fun r l => ⟨0,fun _ _ _ _ => by unfold Near;grind⟩⟩
def real (s : Sequence) : Complete := Quotient.mk same s
def scalar (x : Rat) := real (constant x)
def product (a b : Sequence) : Sequence := ⟨_,a.cauchy.mul b.cauchy⟩
def sum (a b : Sequence) : Sequence := ⟨_,a.cauchy.add b.cauchy⟩
def negative (a : Sequence) : Sequence := ⟨_,a.cauchy.neg⟩

instance : IntCast Complete := ⟨fun a => scalar (a:Rat)⟩
instance : Add Complete := ⟨fun a b => Quotient.liftOn₂ a b (fun x y => real (sum x y))
  (fun _ _ _ _ e f => Quotient.sound (Towards.add e f))⟩
instance : Mul Complete := ⟨fun a b => Quotient.liftOn₂ a b (fun x y => real (product x y))
  (fun _ _ _ _ e f => Quotient.sound (Towards.mul e f))⟩
instance : Neg Complete := ⟨fun a => Quotient.liftOn a (fun x => real (negative x))
  (fun _ _ e => Quotient.sound (Towards.neg e))⟩

theorem eq {s t : Sequence} : real s=real t ↔ Towards s.val t.val :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩
theorem pointwise {s t : Sequence} (h : ∀ i,s.val i=t.val i) : real s=real t := by
  apply eq.mpr;rw [funext h];exact t.cauchy

theorem rep (x : Complete) : ∃ s, x=real s := by
  refine Quotient.inductionOn x ?_
  exact fun y => ⟨y,rfl⟩
theorem cast (a : Int) : (a:Complete)=real (constant a) := rfl
theorem neg (a : Sequence) : -real a=real (negative a) := rfl
theorem add (a b : Sequence) : real a+real b=real (sum a b) := rfl
theorem mul (a b : Sequence) : real a*real b=real (product a b) := rfl
end Arch
end Sel05
