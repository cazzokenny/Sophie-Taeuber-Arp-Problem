import Plus.CutSlice
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
namespace Cut20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}


/-- Sum on the half-open integer interval [a,b). -/
def acc (a b : Int) (F : Int → Int) := sum F a (b-a).toNat

theorem accLe (h : ∀ j,a≤j → j<b → F j≤G j) : acc a b F≤acc a b G := by
  have e (n : Nat) (w : a+n≤b) : sum F a n≤sum G a n := by
    induction n with
    | zero => exact Int.le_refl 0
    | succ n ih =>
      rw [sum,sum];have := h (a+n) (by omega) (by omega)
      have := ih (by omega);omega
  by_cases l : a≤b
  · exact e _ (by omega)
  simp only [acc,show (b-a).toNat=0 by omega,sum,Int.le_refl]

theorem accEq (h : ∀ j,a≤j → j<b → F j=G j) : acc a b F=acc a b G := by
  exact Int.le_antisymm (accLe (fun i x y => Int.le_of_eq (h i x y)))
    (accLe (fun i x y => Int.le_of_eq (h i x y).symm))

theorem accAdd (a b : Int) (F G : Int → Int) :
    acc a b (fun j => F j+G j)=acc a b F+acc a b G := sumAdd F G _ _
theorem accSub (a b : Int) (F G : Int → Int) :
    acc a b (fun j => F j-G j)=acc a b F-acc a b G := sumSub F G _ _

theorem accConst (d : a≤b) (w : Int) : acc a b (fun _ => w)=w*(b-a) := by
  have f (n : Nat) : sum (fun _ => w) a n=w*n := by
    induction n with
    | zero => simp [sum]
    | succ n ih => rw [sum,ih,Int.natCast_succ,Int.mul_add,Int.mul_one]
  rw [acc,f,show ((b-a).toNat:Int)=b-a by omega]

def strip (x z w y : Int) := if x≤y ∧ y<z then w else 0
theorem stripSum (h : a≤x) (i : x≤z) (j : z≤b) (w : Int) :
    acc a b (strip x z w)=w*(z-x) := by
  have f (n : Nat) : sum (strip x z w) a n=w*sum (interval x z) a n := by
    induction n with
    | zero => simp [sum]
    | succ n ih =>
      simp only [sum,ih,Int.mul_add]
      unfold strip interval;split <;> simp
  rw [acc,f,len _ _ _ _ h i,show max 0 (min z (a+((b-a).toNat:Int))-x)=z-x by omega]

def fee (q : Box) := strip q.c q.d (breadth q)
theorem costWhole (H : Data p s k ps C D) (m : q∈ps) (v : moves q) :
    (p:Int)*acc (-s) s (fee q)=3*s^2 := by
  have := limits H.g m
  have := H.g.ok _ m;unfold Box.ok at this
  rw [fee,stripSum (by omega) (by omega) (by omega),←Int.mul_assoc]
  exact (moverArea H m v).2
end Cut20
