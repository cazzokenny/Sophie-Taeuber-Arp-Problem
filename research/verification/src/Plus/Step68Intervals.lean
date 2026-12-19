import Plus.Step68Exponent
namespace Exchange68
set_option maxHeartbeats 1500000

abbrev Seg := Nat × Nat
def width (t : List Seg) := (t.map Prod.fst).sum
def hits (t : List Seg) := (t.map Prod.snd).sum
variable {J X S K L : Nat} {t : List Seg}
theorem pick (p : 0<hits t) (e : ∀ z∈t, 0<z.1) :
    ∃ z∈t, hits t≤2*t.length*z.2 ∧ hits t*z.1≤2*width t*z.2 := by
  have b : t≠[] := by intro h;subst t;simp [hits] at p
  have j : 0<t.length := by cases t <;> simp_all
  have u : 0<width t := by
    cases t with
    | nil => contradiction
    | cons z t =>
      have := e z (by simp)
      simp only [width,List.map_cons,List.sum_cons];omega
  apply Classical.byContradiction
  intro w
  have r : ∀ z∈t, 2*t.length*width t*z.2+1≤hits t*t.length*z.1+hits t*width t := by
    intro z k
    by_cases l : hits t≤2*t.length*z.2
    · have h : 2*width t*z.2<hits t*z.1 := by
        apply Nat.lt_of_not_ge;intro a;exact w ⟨z,k,l,a⟩
      have := Nat.mul_lt_mul_of_pos_left h j;grind
    have := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge l) u
    grind
  have aux (s : List Seg) (h : ∀ z∈s, 2*t.length*width t*z.2+1≤hits t*t.length*z.1+hits t*width t) :
      2*t.length*width t*hits s+s.length≤hits t*t.length*width s+hits t*width t*s.length := by
    induction s with
    | nil => simp [width,hits]
    | cons z s ih =>
      rw [List.forall_mem_cons] at h
      have k := ih h.2;have a := h.1
      simp only [width,hits,List.map_cons,List.sum_cons,List.length_cons] at *
      grind
  have := aux t r
  grind

theorem sumIntervals (squares : ∀ z∈t, z.2^5≤L^5*z.1^3)
    (pos : ∀ z∈t, 0<z.1) (span : width t≤2*X) :
    hits t^5≤(4*L)^5*X^3*t.length^2 := by
  by_cases p : hits t=0
  · simp [p]
  obtain ⟨z,h,a,b⟩ := pick (by omega : 0<hits t) pos
  have g := Nat.mul_le_mul (Nat.pow_le_pow_left a 2) (Nat.pow_le_pow_left b 3)
  have k := Nat.mul_le_mul_left ((2*t.length)^2*(2*width t)^3) (squares z h)
  rw [Nat.mul_pow (hits t), Nat.mul_pow (2*t.length),Nat.mul_pow (2*width t)] at g
  have j : hits t^5*z.1^3≤(2*t.length)^2*(2*width t)^3*z.2^5 := by
    rw [show hits t^5=hits t^2*hits t^3 from Nat.pow_add _ 2 3,
        show z.2^5=z.2^2*z.2^3 from Nat.pow_add _ 2 3]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans g (Nat.le_of_eq (by ac_rfl)))
  have l : 2*width t≤4*X := by omega
  have r := Nat.mul_le_mul_right (L^5*z.1^3) (Nat.mul_le_mul
    (Nat.pow_le_pow_left (show 2*t.length≤4*t.length by omega) 2) (Nat.pow_le_pow_left l 3))
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (pos z h) (n:=3))
  apply Nat.le_trans (Nat.le_trans j (Nat.le_trans k r))
  rw [Nat.mul_pow 4 t.length,Nat.mul_pow 4 X,Nat.mul_pow 4 L,show (4:Nat)^5=4^2*4^3 by decide]
  exact Nat.le_of_eq (by ac_rfl)
theorem fromProgressions {n m B A C M : Nat} {g : Nat → List Seg}
    (budget : B*m≤2*n) (size : M≤A*B^5) (marks : m≤K*total (fun i => hits (g i)) M)
    (len : ∀ i, 0<i → i≤M → width (g i)≤2*n)
    (pos : ∀ i, 0<i → i≤M → ∀ z∈g i, 0<z.1)
    (sq : ∀ i, 0<i → i≤M → ∀ z∈g i, z.2^5≤L^5*z.1^3)
    (pieces : ∀ i, 0<i → i≤M → (g i).length^3*i≤C*n^2*B^6) :
    m^92≤(2*K)^15*(4*L)^15*C^2*A^13*2^77*n^90 :=
  pathBound (J:=fun i => (g i).length) budget size marks
    (fun i h r => sumIntervals (sq i h r) (pos i h r) (len i h r)) pieces
end Exchange68
