import Plus.Step68Census
import Plus.Step68Cuts
namespace Grid68
open Mondrian Cut68
set_option maxHeartbeats 1300000

def sigma : Nat → (Nat → Nat) → Nat
  | 0,_ => 0
  | n+1,f => sigma n f + f n
def ell (a b x : Nat) := if a≤x ∧ x<b then 1 else 0

theorem split (n : Nat) (f g : Nat → Nat) :
    sigma n (fun i => f i+g i)=sigma n f+sigma n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sigma,ih,sigma,sigma];omega
theorem times (n : Nat) (c : Nat) (f : Nat → Nat) :
    sigma n (fun i => c*f i)=c*sigma n f := by
  induction n with
  | zero => simp [sigma]
  | succ n ih => rw [sigma,ih,sigma,Nat.mul_add]
theorem constant (n c : Nat) : sigma n (fun _ => c)=n*c := by
  induction n with
  | zero => simp [sigma]
  | succ n ih => rw [sigma,ih,Nat.succ_mul]
theorem span (a b n : Nat) : sigma n (ell a b)=min b n-a := by
  induction n with
  | zero => simp [sigma]
  | succ n ih => rw [sigma,ih];unfold ell;split <;> omega

theorem rigid {n d : Nat} {f : Nat → Nat} (h : ∀ i<n, f i≤d) (e : sigma n f=n*d) :
    ∀ i<n, f i=d := by
  have bound (r : Nat) (a : r≤n) : sigma r f≤r*d := by
    induction r with
    | zero => simp [sigma]
    | succ r ih =>
      rw [sigma,Nat.succ_mul];have := ih (by omega);have := h r (by omega);omega
  intro i m
  suffices all : ∀ r, r≤n → sigma r f=r*d → i<r → f i=d from all n (by omega) e m
  intro r;induction r with
  | zero => intros;omega
  | succ r ih =>
    intro a z b;rw [sigma,Nat.succ_mul] at z
    have := bound r (by omega);have := h r (by omega)
    by_cases k : i=r
    · subst r;omega
    exact ih (by omega) (by omega) (by omega)

def inside (a : Rect) (i j : Nat) := a.x≤i ∧ i<a.u ∧ a.y≤j ∧ j<a.v
def cell (a : Rect) (i j : Nat) := ell a.x a.u i * ell a.y a.v j
def countAt (l : List Rect) (i j : Nat) := (l.map (fun a => cell a i j)).sum
def squares (l : List Rect) := (l.map (fun a => (a.u-a.x)*(a.v-a.y))).sum
def profile (D : Nat) (l : List Rect) (i : Nat) := sigma D (countAt l i)

variable {D n i j : Nat} {l : List Rect} {a : Rect}
theorem unpackValid (p : valid D n a=true) :
    a.x<a.u ∧ a.u≤D ∧ a.y<a.v ∧ a.v≤D ∧ n*(a.u-a.x)*(a.v-a.y)=D*D :=
  of_decide_eq_true p
theorem sumArea (p : ∀ a∈l, valid D n a=true) : n*squares l=l.length*(D*D) := by
  induction l with
  | nil => simp [squares]
  | cons a l ih =>
    rw [List.forall_mem_cons] at p
    have e := (unpackValid p.1).2.2.2.2
    unfold squares at *
    rw [List.map_cons,List.sum_cons,Nat.mul_add,ih p.2,←Nat.mul_assoc,e,List.length_cons,Nat.succ_mul]
    omega

theorem perBox (d : valid D n a=true) :
    sigma D (fun i => sigma D (cell a i))=(a.u-a.x)*(a.v-a.y) := by
  have h := unpackValid d
  have v (i : Nat) : sigma D (cell a i)=(a.v-a.y)*ell a.x a.u i := by
    unfold cell;rw [times,span,Nat.min_eq_left h.2.2.2.1,Nat.mul_comm]
  rw [show (fun i => sigma D (cell a i))=(fun i => (a.v-a.y)*ell a.x a.u i) from funext v,
    times,span,Nat.min_eq_left h.2.1,Nat.mul_comm]

theorem sweep (p : ∀ a∈l, valid D n a=true) : sigma D (profile D l)=squares l := by
  induction l with
  | nil =>
    have e : profile D []=fun _ => 0 := by
      funext i;change sigma D (fun _ => 0)=0
      rw [constant,Nat.mul_zero]
    rw [e,constant,Nat.mul_zero];rfl
  | cons a l ih =>
    rw [List.forall_mem_cons] at p
    have e (i : Nat) : profile D (a::l) i=sigma D (cell a i)+profile D l i := by
      have r : countAt (a::l) i=fun j => cell a i j+countAt l i j := by
        funext j;simp [countAt]
      unfold profile;rw [r,split]
    rw [show profile D (a::l)=(fun i => sigma D (cell a i)+profile D l i) from funext e,
      split,perBox p.1,ih p.2]
    simp [squares]

theorem here (p : inside a i j) : cell a i j=1 := by unfold inside at p;unfold cell ell;grind
theorem absent (p : ¬inside a i j) : cell a i j=0 := by unfold inside at p;unfold cell ell;grind
theorem emptyCell (q : ∀ a∈l, ¬inside a i j) : countAt l i j=0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.forall_mem_cons] at q
    have h := ih q.2
    unfold countAt at *;rw [List.map_cons,List.sum_cons,absent q.1,h]

theorem atMostOne (p : separated l=true) (i j : Nat) : countAt l i j≤1 := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    rw [separated,Bool.and_eq_true,List.all_eq_true] at p
    have v : countAt (a::l) i j=cell a i j+countAt l i j := by simp [countAt]
    rw [v]
    by_cases k : inside a i j
    · have t : ∀ b∈l, ¬inside b i j := by
        intro b m
        have u := of_decide_eq_true (show decide (a.u≤b.x ∨ b.u≤a.x ∨ a.v≤b.y ∨ b.v≤a.y)=true from p.1 b m)
        unfold inside at *;omega
      rw [here k,emptyCell t];omega
    rw [absent k,Nat.zero_add];exact ih p.2

theorem allCells (k : 0<n) (e : l.length=n) (v : ∀ a∈l, valid D n a=true)
    (h : separated l=true) (s : i<D) (t : j<D) : countAt l i j=1 := by
  have full : sigma D (profile D l)=D*D := by
    rw [sweep v]
    apply Nat.eq_of_mul_eq_mul_left k
    rw [sumArea v,e]
  have b (r : Nat) (i : Nat) : sigma r (countAt l i)≤r := by
    induction r with
    | zero => exact Nat.le_refl _
    | succ r ih => rw [sigma];have := atMostOne h i r;omega
  have a := rigid (f:=profile D l) (fun i _ => b D i) full i s
  exact rigid (n:=D) (f:=countAt l i) (d:=1) (fun j _ => atMostOne h i j)
    (by rw [Nat.mul_one];exact a) j t
end Grid68
