import Plus.WheelDrops
namespace Wheel12
set_option maxHeartbeats 1500000

/-- With the marked rim edge absent, write u(i) for potential relative
to the hub. The terminal difference is one. -/
def total (u : Nat → Rat) : Nat → Rat
| 0 => 0
| i+1 => total u i+1/u i

structure Rim (n : Nat) (u : Nat → Rat) : Prop where
  ends : u (n-1)-u 0=1
  nonzero : ∀ i, i<n → u i≠0
  edges : ∀ i, i+1<n → u (i+1)≠u i
  hub : total u n=0
  balance : ∀ i, i+2<n →
    1/(u (i+1)-u i)+1/u (i+1)=1/(u (i+2)-u (i+1))

structure Dual (n : Nat) (x u : Nat → Rat) : Prop where
  closed : x n=x 0
  run : ∀ i, i<n → (x (i+1)-x i)*u i=1
  cross : ∀ i, i+1<n → x (i+1)*(u (i+1)-u i)=1

def mass (n : Nat) : Rat := 2*(n:Rat)-1
def integrate (u : Nat → Rat) (i : Nat) :=
  (1/(u 1-u 0)-1/u 0)+total u i
def reciprocal (x : Nat → Rat) (i : Nat) := 1/(x (i+1)-x i)

variable {n : Nat} {u x : Nat → Rat}

theorem asInv {a b : Rat} (p : a*b=1) : 1/b=a := by
  have t := Rat.div_mul_cancel (a:=1) (by grind : b≠0)
  grind

theorem Rim.dual (q : Rim n u) : Dual n (integrate u) u := by
  refine ⟨by simp [integrate,total,q.hub],?_,?_⟩
  · intro i h
    have a := Rat.div_mul_cancel (a:=1) (q.nonzero i h)
    unfold integrate;rw [total];grind
  · intro i h
    have a : integrate u (i+1)=1/(u (i+1)-u i) := by
      induction i with
      | zero => unfold integrate;rw [total,total];grind
      | succ i ih =>
        have b := ih (by omega)
        have d := q.balance i h
        unfold integrate at b ⊢
        rw [total];grind
    rw [a];exact Rat.div_mul_cancel (by have := q.edges i h;grind)

theorem massPos (p : 0<n) : 0<mass n := by
  have t := Rat.natCast_le_natCast.mpr (show 1≤n by omega)
  rw [Rat.natCast_ofNat] at t;unfold mass;grind

theorem Dual.pairing (q : Dual n x u) (p : 0<n) :
    x 0*(u (n-1)-u 0)=mass n := by
  have h : ∀ i, i<n → x (i+1)*u i=x 0*u 0+2*(i:Rat)+1 := by
    intro i
    induction i with
    | zero =>
      intro h;have := q.run 0 h
      simp;grind
    | succ i ih =>
      intro h
      have a := q.run (i+1) h
      have b := q.cross i h
      have t := ih (by omega)
      rw [Rat.natCast_add,Rat.natCast_ofNat];grind
  have t := h (n-1) (by omega)
  have z : (↑(n-1):Rat)+1=n := by
    have a := congrArg (fun k : Nat => (k:Rat)) (show n-1+1=n by omega)
    dsimp only at a
    rwa [Rat.natCast_add,Rat.natCast_ofNat] at a
  rw [show n-1+1=n by omega,q.closed] at t;unfold mass;grind

theorem Dual.spoke (q : Dual n x u) (a : x 0≠0) : Cycle n 1 x := by
  refine ⟨q.closed,?_,?_,?_⟩
  · intro i l
    by_cases e : i=n
    · rw [e,q.closed];exact a
    cases i with
    | zero => exact a
    | succ j => have := q.cross j (by omega);grind
  · intro i l;have := q.run i l;grind
  · intro i l
    have b := q.cross i l
    have t := asInv (q.run i (by omega))
    have v := asInv (q.run (i+1) l)
    simp only [Rat.div_def] at t v ⊢
    grind

theorem Dual.rim (q : Dual n x u) (p : 0<n) (a : x 0=mass n) : Rim n u := by
  have r : ∀ i, i<n → 1/u i=x (i+1)-x i := by
    intro i l;apply asInv; exact q.run i l
  have b : ∀ i, i+1<n → 1/(u (i+1)-u i)=x (i+1) := by
    intro i l; exact asInv (q.cross i l)
  refine ⟨?_,?_,?_,?_,?_⟩
  · have := q.pairing p; have := massPos p;grind
  · intro i h;have := q.run i h;grind
  · intro i h;have := q.cross i h;grind
  · have t : ∀ i, i≤n → total u i=x i-x 0 := by
      intro i
      induction i with
      | zero => intro; rw [total];grind
      | succ i ih => intro h;rw [total,r i (by omega),ih (by omega)];grind
    rw [t n (by omega),q.closed];grind
  · intro i l;rw [b i (by omega),r _ (by omega),b _ l];grind

theorem Cycle.dual (s : Cycle n 1 x) : Dual n (fun i => mass n*x i) (reciprocal (fun i => mass n*x i)) := by
  have r : ∀ i, i<n → 1/(mass n*x (i+1)-mass n*x i)*mass n=1/(x (i+1)-x i) := by
    intro i h
    have := massPos (show 0<n by omega);have := s.edge i h
    have a := Rat.div_mul_cancel (a:=1) (by grind : mass n*x (i+1)-mass n*x i≠0)
    exact (asInv (by grind : 1/(mass n*x (i+1)-mass n*x i)*mass n*(x (i+1)-x i)=1)).symm
  refine ⟨by rw [s.closed],?_,?_⟩
  · intro i l;dsimp [reciprocal]
    have := massPos (show 0<n by omega);have := s.edge i l
    rw [Rat.mul_comm];exact Rat.div_mul_cancel (by grind)
  · intro i l
    have t := s.balance i l
    have a := r i (by omega)
    have b := r (i+1) l
    dsimp [reciprocal]
    simp only [Rat.div_def] at t a b ⊢
    grind
end Wheel12
