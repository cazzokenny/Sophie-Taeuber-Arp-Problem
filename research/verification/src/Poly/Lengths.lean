import Poly.Cells
namespace Poly.Lengths
/-! Positive fractions (unreduced) are compared by cross multiplication.
The seed is the width sequence in units of 275 from platers and contributors.
See LICENSE-Mondrian.txt in this project. -/
def seed : List Nat :=
  [768,1280,14080,1408,12672,1584,11088,1848,7700,1540,5775,1925,
   4200,1575,1920,6720,1680,3465,2688,1792,2240,5040,5376,8960]
abbrev Fr := Nat × Nat
def widths : List Fr := seed.map fun n => (n,16128)
def heights : List Fr := seed.map fun n => (672,n)
def mul (a b : Fr) : Fr := (a.1*b.1,a.2*b.2)
def lt (a b : Fr) : Bool := a.1*b.2 < b.1*a.2
def positive (a : Fr) : Bool := a.1 > 0 && a.2 > 0
def short (N : Nat) (a : Fr) : Fr :=
  let t := (3*a.2,N*a.1)
  if lt t a then t else a

/-- Return the full lengths removed and the next length, after n removals. -/
def peel (N r stop : Nat) : Nat → Fr → List Fr × Fr
  | 0,x => ([],x)
  | n+1,x =>
    let k := stop+n
    let y := if r = 0 then (3*k*x.2,N*x.1) else ((6*N*k+r*r)*x.2,2*N*N*x.1)
    let (xs,u) := peel N r stop n y
    (x::xs,u)

def arm (N m : Nat) (first : Bool) : List Fr :=
  let more := N == 385 && first
  let n := if more then 48 else 24
  let start := if first then (1,1) else (3*m,N)
  let (xs,u) := peel N 0 n (m-n) start
  let labels := if more then widths ++ heights else if N == 77 then heights else widths
  xs ++ labels.map (mul u)
def lengths (m : Nat) : List Fr :=
  let r := 1 + m%2
  let N := 3*m + r
  let start := if r = 1 then (N+1,N) else (N*N+N+2,N*(N+2))
  let (gs,_) := peel N r 1 (m+r-2) start
  gs ++ arm N m true ++ arm N m false
def increasing : List Fr → Bool
  | [] => true
  | [x] => positive x
  | x::y::xs => positive x && lt x y && increasing (y::xs)
def test (m : Nat) : Bool :=
  let N := 3*m+1+m%2
  let xs := (lengths m).map (short N)
  xs.length == N-2 && increasing (order lt 11 xs)

/-- The verification of the sorted list implies distinct short sides in the original list. -/
theorem trans {x y z : Fr} (h : lt x y = true) (g : lt y z = true)
    : lt x z = true := by
  simp only [lt,decide_eq_true_eq] at *
  have v : x.1 * z.2 * y.2 < z.1 * x.2 * y.2 := by
    by_cases b : x.2 = 0
    · simp [b] at h
    have u := Nat.mul_le_mul_right z.2 (Nat.le_of_lt h)
    have w := Nat.mul_lt_mul_of_pos_right g (Nat.pos_of_ne_zero b)
    grind
  exact Nat.lt_of_mul_lt_mul_right v
theorem increasing_pw (xs : List Fr) (h : increasing xs = true) :
    xs.Pairwise (fun a b => lt a b = true) ∧ ∀ a ∈ xs, positive a = true := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simpa [increasing] using h
    | cons b xs =>
      simp only [increasing, Bool.and_eq_true] at h
      have K := ih h.2
      constructor
      · refine List.pairwise_cons.mpr ⟨?_,K.1⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact h.1.2
        · exact trans h.1.2 ((List.pairwise_cons.mp K.1).1 t ht)
      · exact List.forall_mem_cons.mpr ⟨h.1.1,K.2⟩

def Unequal (a b : Fr) : Prop := a.1*b.2 ≠ b.1*a.2
theorem test_sound (m : Nat) (h : test m = true) :
    ((lengths m).map (short (3*m+1+m%2))).Pairwise Unequal := by
  unfold test at h
  simp only [Bool.and_eq_true] at h
  have t := (increasing_pw _ h.2).1
  have g : (order lt 11 ((lengths m).map (short (3*m+1+m%2)))).Pairwise Unequal := by
    apply t.imp
    intro a b u
    simp [lt] at u
    exact Nat.ne_of_lt u
  exact (order_perm lt 11 _).pairwise_iff (by intro a b e; exact Ne.symm e) |>.mp g
end Poly.Lengths
