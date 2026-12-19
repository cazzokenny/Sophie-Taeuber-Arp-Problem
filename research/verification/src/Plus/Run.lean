import Plus.Finite73
/-! Weight-indexed cut lengths for the infinite comparison in Study 07. -/
open Poly Poly.Lengths Peel
namespace Exact
set_option maxHeartbeats 1200000
theorem descend {a b : Nat} {P : Nat → Prop} (top : P b)
    (step : ∀ j, a≤j → j<b → P (j+1) → P j)
    {j : Nat} (l : a≤j) (h : j≤b) : P j := by
  induction e : b-j generalizing j with
  | zero => rwa [show j=b by omega]
  | succ k ih => exact step j l (by omega) (ih (by omega) (by omega) (by omega))

def down (R D x : Rat) (n : Nat) : Nat → Rat
  | 0 => x
  | k+1 => (((n-k-1:Nat):Rat)*R+D)/down R D x n k
def run (R D x : Rat) (n j : Nat) := down R D x n (n-j)
theorem top (R D x : Rat) (n : Nat) : run R D x n n=x := by simp [run,down]
theorem pred (R D x : Rat) (n j : Nat) (h : j<n) :
    run R D x n j = ((j:Rat)*R+D)/run R D x n (j+1) := by
  unfold run
  rw [show n-j=n-(j+1)+1 by omega,down,show n-(n-(j+1))-1=j by omega]

structure Progress (u : Nat → Rat) (R D : Rat) (n : Nat) : Prop where
  pos : ∀ j, 1≤j → j≤n → 0<u j
  product : ∀ j, 1≤j → j<n → u j*u (j+1)=j*R+D

theorem runLaw {R D x : Rat} {n : Nat} (p : 0<R) (d : 0≤D) (t : 0<x) :
    Progress (run R D x n) R D n := by
  have l : ∀ j, 1≤j → j≤n → 0<run R D x n j := by
    intro j hj hi
    refine descend (P:=fun j => 0<run R D x n j) (by dsimp only;rw [top];exact t) ?_ hj hi
    intro i z y g
    rw [pred _ _ _ _ _ y,Rat.div_def]
    have := Rat.mul_pos (Rat.natCast_pos.mpr z) p
    exact Rat.mul_pos (by grind) (Rat.inv_pos.mpr g)
  refine ⟨l,?_⟩
  intro j hj hi
  have := l (j+1) (by omega) hi
  rw [pred _ _ _ _ _ hi,Rat.div_mul_cancel (by grind)]

variable {u v : Nat → Rat} {R D : Rat} {n : Nat}
theorem Progress.two (h : Progress u R D n) {j : Nat} (l : 1≤j) (k : j+2≤n) :
    u j*(((j:Rat)+1)*R+D)=u (j+2)*(j*R+D) := by
  have a := h.product j l (by omega)
  have b := h.product (j+1) (by omega) k
  rw [cast1] at b
  rw [←a,←b];grind
theorem Progress.less (h : Progress u R D n) (p : 0<R) {i j : Nat}
    (l : 1≤i) (k : j≤n) (ij : i<j) (eq : i%2=j%2) : u i<u j := by
  have step (m : Nat) (a : 1≤m) (b : m+2≤n) : u m<u (m+2) := by
    have h1 := h.product m a (by omega)
    have h2 := h.product (m+1) (by omega) b
    rw [cast1] at h2
    apply small (h.pos (m+1) (by omega) (by omega))
    grind
  induction e : j-i using Nat.strongRecOn generalizing i with
  | ind z ih =>
    have a := step i l (by omega)
    by_cases b : i+2=j
    · rwa [←b]
    have c := ih (i:=i+2) (j-(i+2)) (by omega) (by omega) (by omega) (by omega) rfl
    grind

theorem Progress.straight (h : Progress u R 0 n) (p : 0<R) {j : Nat}
    (l : 1≤j) (k : j+2≤n) : u j*((j:Rat)+1)=u (j+2)*j := by
  apply canc p;have := h.two l k;grind

def descending (u : Nat → Rat) (stop : Nat) : Nat → List Rat
  | 0 => []
  | k+1 => u (stop+k+1)::descending u stop k

theorem matchPeel {N r : Nat} {A c S : Rat} (a : Law N r A c S)
    (h : ∀ j, 1≤j → j≤n → 0<u j)
    (f : ∀ j, 1≤j → j<n → 2*u j*u (j+1)=2*j*A+c^2)
    (stop : Nat) (hs : 1≤stop) (k : Nat) {q : Fr} (l : stop+k≤n)
    (i : Reads q (u (stop+k))) :
    Names (peel N r stop k q).1 (descending u stop k) ∧
    Reads (peel N r stop k q).2 (u stop) := by
  induction k generalizing q with
  | zero => exact ⟨.nil,i⟩
  | succ k ih =>
    rw [←Nat.add_assoc] at i
    have t := a.read i (stop+k) (h (stop+k) (by omega) (by omega))
      (by have := f (stop+k) (by omega) (by omega);grind)
    have z := ih (by omega) t
    rw [peel,descending]
    exact ⟨.cons i z.1,z.2⟩
#print axioms matchPeel
end Exact
