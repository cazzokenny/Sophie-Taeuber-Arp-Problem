import Plus.Step68Component
namespace Atoms68
open Classical
set_option maxHeartbeats 1300000
variable {T : Type} {A B C S : Side T} {h : Side T → Nat}
def Proper (A : Side T) := (∃ x, A x) ∧ (∃ x, ¬A x)
def Receiver (h : Side T → Nat) (A : Side T) := Proper A ∧ h A=1 ∧ h (rest A)=0
def apart (A B : Side T) := ∀ x, A x → ¬B x
theorem apart.flip (e : apart A B) : apart B A := fun x b a => e x a b
theorem restRest (A : Side T) : rest (rest A)=A := by funext i;simp [rest]

abbrev Row (T : Type) := T → Rat
abbrev Forms (T : Type) := T → Side T → Row T → Row T → Rat
def rankTwo (L : Row T → Row T → Rat) :=
  ∀ x y z, ∃ a b c : Rat, (a≠0 ∨ b≠0 ∨ c≠0) ∧ ∀ v, a*L x v+b*L y v+c*L z v=0
noncomputable def mask (A : Side T) (x : Row T) : Row T := fun i => if A i then x i else 0

-- The first parameter of M chooses the balancing coordinate. All other
-- coordinates can vary freely. Tests on a sender avoiding that coordinate
-- use just the coordinates on that sender.
structure Blocks (h : Side T → Nat) (M : Forms T) : Prop where
  add : ∀ i A B, apart A B → ∀ x y, M i (join A B) x y=M i A x y+M i B x y
  total : ∀ i A x y, M i A x y+M i (rest A) x y=0
  zero : ∀ i A x, M i A x (fun _ => 0)=0 ∧ M i A (fun _ => 0) x=0
  limited : ∀ i A, Receiver h A → rankTwo (M i A)
  active : ∀ i A, Proper A → ¬A i → h A=0 → ∃ x y, M i A x y≠0
  restrict : ∀ i A, Proper A → ¬A i → h A=0 → ∀ x y,
    M i A x y=M i A (mask A x) (mask A y)

variable {M : Forms T} {i : T}
theorem twiceMask (A : Side T) (x : Row T) : mask A (mask A x)=mask A x := by
  funext j;unfold mask;split <;> grind
theorem otherMask (k : apart A B) (x : Row T) : mask A (mask B x)=fun _ => 0 := by
  funext j;unfold mask;have := k j;split <;> grind

theorem diagonal (m : Blocks h M) (p : Proper A) (u : ¬A i) (a : h A=0) :
    ∃ x y, M i A (mask A x) (mask A y)≠0 := by
  obtain ⟨x,y,q⟩ := m.active i A p u a
  rw [m.restrict i A p u a] at q
  exact ⟨x,y,q⟩

theorem zeroL (m : Blocks h M) (p : Proper A) (u : ¬A i) (a : h A=0)
    (e : apart A B) (x y : Row T) : M i A (mask B x) y=0 := by
  rw [m.restrict i A p u a,otherMask e];exact (m.zero i A _).2
theorem zeroR (m : Blocks h M) (p : Proper A) (u : ¬A i) (a : h A=0)
    (e : apart A B) (x y : Row T) : M i A x (mask B y)=0 := by
  rw [m.restrict i A p u a,otherMask e];exact (m.zero i A _).1

theorem noTriple (m : Blocks h M) (p : Proper A) (q : Proper B) (r : Proper C)
    (a : h A=0) (b : h B=0) (c : h C=0) (ab : apart A B) (ac : apart A C) (bc : apart B C)
    (z : Receiver h S) (e : rest S=join (join A B) C) : False := by
  obtain ⟨i,t⟩ := z.1.1
  have j : ¬join (join A B) C i := by rw [←e];exact fun f => f t
  have u : ¬A i := fun k => j (.inl (.inl k))
  have v : ¬B i := fun k => j (.inl (.inr k))
  have w : ¬C i := fun k => j (.inr k)
  obtain ⟨x,x',f⟩ := diagonal m p u a
  obtain ⟨y,y',g⟩ := diagonal m q v b
  obtain ⟨z₀,z',d⟩ := diagonal m r w c
  have j₁ : apart (join A B) C := fun j d => d.elim (ac j) (bc j)
  have formula (l n : Row T) : M i S l n= -(M i A l n+M i B l n+M i C l n) := by
    have r₁ := m.total i S l n
    rw [e,m.add i _ _ j₁,m.add i _ _ ab] at r₁;grind
  obtain ⟨α,β,γ,ne,k⟩ := m.limited i S z (mask A x) (mask B y) (mask C z₀)
  have test (n) := k n
  have ka := test (mask A x')
  have kb := test (mask B y')
  have kc := test (mask C z')
  simp only [formula,zeroL m p u a ab,zeroL m p u a ac,zeroL m q v b ab.flip,
    zeroL m q v b bc,zeroL m r w c ac.flip,zeroL m r w c bc.flip,
    zeroR m p u a ab,zeroR m p u a ac,zeroR m q v b ab.flip,zeroR m q v b bc,
    zeroR m r w c ac.flip,zeroR m r w c bc.flip] at ka kb kc
  grind
end Atoms68
