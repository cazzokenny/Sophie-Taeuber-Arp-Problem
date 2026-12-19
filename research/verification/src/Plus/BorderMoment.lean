import Plus.BorderTop
open Poly Poly.Edge Rail20
namespace Border19
set_option maxHeartbeats 3300000
set_option linter.unusedSectionVars false
variable {p m : Nat} {s k t a b x y u v r z i j n w : Int} {ps ds : List Box} {q C D : Box} {c : Cell}
variable {up : Bool}


def kind (up : Bool) (q : Box) := if up then alongZ q else alongX q
instance (up : Bool) (q : Box) : Decidable (kind up q) := by unfold kind;infer_instance
def face (up : Bool) : Nat := if up then 0 else 2
def gap (up : Bool) (q : Box) := q.area-2*M (face up) q
def tax (up : Bool) (s k : Int) := if up then 2*s+k else k
def pay (up : Bool) (q : Box) := if kind up q then q.area else 0

theorem gapX (q : Box) : gap true q=
    (2*q.b-loss q)*loss q+2*tip q*(q.b-q.a-bot q) := by
  simp only [gap,face,M,axes,J,loss,bot,tip,Box.area,id];simp;grind
theorem gapZ (q : Box) : gap false q=
    (-2*q.e-loss q)*loss q+2*tip q*(q.f-q.e-bot q) := by
  simp [gap,face,M,axes,swapZ,J,loss,bot,tip,Box.area];grind

theorem gapPin (s k t : Int) :
    gap true (cap s k t)=2*s*k-k^2 ∧ gap false (cap s k t)=k^2 := by
  rw [gapX,gapZ];simp only [loss,bot,tip,cap];constructor <;> grind

theorem gapPara (o : q.ok) (a : para q) (up : Bool) : gap up q=pay up q := by
  have b := separate o
  rcases (sortBox o).mp a with (h|h)|h
  · have j := b.1 h
    cases up <;> simp [gap,pay,kind,h,j,face,M,axes,J,swapZ,Box.area] <;>
      unfold alongX at h <;> grind
  · have j : ¬alongX q := fun v => b.1 v h
    cases up <;> simp [gap,pay,kind,h,j,face,M,axes,J,swapZ,Box.area] <;>
      unfold alongZ at h <;> grind
  have y : ¬alongX q := fun v => b.2 h (.inl v)
  have z : ¬alongZ q := fun v => b.2 h (.inr v)
  cases up <;> simp [gap,pay,kind,y,z,face,M,axes,J,swapZ,Box.area] <;>
    unfold still at h <;> grind

variable (H : Setup p m s k t ps)
include H

theorem localTax (n : q∈ps) (up : Bool) :
    pay up q≤gap up q+tax up s k*loss q := by
  have v := ok H n
  rcases H.sign _ n with a|a
  · rw [gapPara v a,parZero v a];omega
  have w : ¬kind up q := by
    intro j;have x : para q := (sortBox v).mpr (.inl (by
      cases up
      · exact .inl j
      exact .inr j))
    have := parZero v x;omega
  rw [pay,if_neg w]
  have b := maxLoss H n
  have c := bounds H n
  have i := capacity H n a
  have l := levels H
  unfold Box.ok at v
  have u : 0≤2*tip q := by unfold tip;omega
  cases up
  · rw [gapZ,show tax false s k=k from rfl]
    have := Int.mul_nonneg (show 0≤ -2*q.e-loss q+k by omega) (Int.le_of_lt a)
    have := Int.mul_nonneg u (show 0≤q.f-q.e-bot q by unfold bot;omega)
    grind
  rw [gapX,show tax true s k=2*s+k from rfl]
  have := Int.mul_nonneg (show 0≤2*q.b-loss q+(2*s+k) by omega) (Int.le_of_lt a)
  have := Int.mul_nonneg u (show 0≤q.b-q.a-bot q by unfold bot;omega)
  grind

end Border19
