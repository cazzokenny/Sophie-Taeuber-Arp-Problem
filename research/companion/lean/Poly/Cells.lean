import Std
/-!
Integer strips on the triangular lattice. The two unit cells based at (i,j)
have lower support triples (i,j,i+j) and (i,j,i+j+1).
A box represents the intersection of six closed integral half-planes.
-/
namespace Poly
structure Box where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
deriving DecidableEq, Repr

def hex (s : Int) : Box := ⟨-s,s,-s,s,-s,s⟩
def Box.ok (p : Box) : Prop :=
  p.a < p.b ∧ p.c < p.d ∧ p.e < p.f ∧
  p.a+p.c ≤ p.e ∧ p.e ≤ p.a+p.d ∧ p.e ≤ p.b+p.c ∧
  p.a+p.d ≤ p.f ∧ p.b+p.c ≤ p.f ∧ p.f ≤ p.b+p.d
instance (p : Box) : Decidable p.ok := by unfold Box.ok; infer_instance
def Box.area (p : Box) : Int :=
  2*(p.b-p.a)*(p.d-p.c) - (p.e-p.a-p.c)^2 - (p.b+p.d-p.f)^2
def Box.spectrum (p : Box) : Int :=
  (p.b-p.a)^2 + (p.d-p.c)^2 + (p.f-p.e)^2
def Box.radius (p : Box) : Int := p.a^2+p.b^2+p.c^2+p.d^2+p.e^2+p.f^2
/-- Structurally recursive permutation producer. Only permutation soundness matters.
The fallback at zero fuel concatenates the two lists. -/
def weave {α : Type} (cmp : α → α → Bool) : Nat → List α → List α → List α
  | 0,l,r => l ++ r
  | _+1,[],r => r
  | _+1,l,[] => l
  | n+1,x::l,y::r =>
    if cmp x y then x :: weave cmp n l (y::r) else y :: weave cmp n (x::l) r

theorem weave_perm {α : Type} (cmp : α → α → Bool) (n : Nat) (l r : List α) :
    (weave cmp n l r).Perm (l ++ r) := by
  induction n generalizing l r with
  | zero => simp [weave]
  | succ n ih =>
    cases l with
    | nil => simp [weave]
    | cons x l =>
      cases r with
      | nil => simp [weave]
      | cons y r =>
        rw [weave]
        split
        · exact (ih l (y::r)).cons x
        · exact ((ih (x::l) r).cons y).trans List.perm_middle.symm

def order {α : Type} (cmp : α → α → Bool) : Nat → List α → List α
  | 0,l => l
  | _+1,[] => []
  | _+1,[x] => [x]
  | n+1,x::y::t =>
    let l := x::y::t
    weave cmp l.length (order cmp n (l.take (l.length/2))) (order cmp n (l.drop (l.length/2)))
theorem order_perm {α : Type} (cmp : α → α → Bool) (n : Nat) (l : List α) :
    (order cmp n l).Perm l := by
  induction n generalizing l with
  | zero => simp [order]
  | succ n ih =>
    match l with
    | [] => simp [order]
    | [x] => simp [order]
    | x::y::t =>
      rw [order]
      exact (weave_perm cmp _ _ _).trans (((ih _).append (ih _)).trans
        (List.Perm.of_eq (List.take_append_drop _ _)))

def layoutKey (ps : List Box) := order (· ≤ ·) 8 (ps.map Box.radius)
structure Cell where
  x : Int
  y : Int
  z : Int
  low : x+y ≤ z
  high : z ≤ x+y+1
def Box.has (p : Box) (t : Cell) : Prop :=
  p.a ≤ t.x ∧ t.x < p.b ∧ p.c ≤ t.y ∧ t.y < p.d ∧ p.e ≤ t.z ∧ t.z < p.f
instance (p : Box) (t : Cell) : Decidable (p.has t) := by unfold Box.has; infer_instance
def Box.ind (p : Box) (t : Cell) : Int := if p.has t then 1 else 0
def mass (t : Cell) : List Box → Int
  | [] => 0
  | p::ps => p.ind t + mass t ps
def Covers (h : Box) (ps : List Box) := ∀ t : Cell, mass t ps = h.ind t

/-- Signed differences of step functions at (x, y) or (x, z). -/
abbrev Mark := Bool × Int × Int
def markLe (x y : Mark) : Bool :=
  if x.1 != y.1 then y.1 else if x.2.1 != y.2.1 then x.2.1 ≤ y.2.1 else x.2.2 ≤ y.2.2
def step (t : Cell) (u : Mark) : Int :=
  if u.2.1 ≤ t.x ∧ u.2.2 ≤ (if u.1 then t.z else t.y) then 1 else 0
def pos (p : Box) : List Mark :=
  [(true,p.a,p.e),(false,p.e-p.c,p.c),(false,p.f-p.d,p.d),(true,p.b,p.f)]
def neg (p : Box) : List Mark :=
  [(true,p.e-p.c,p.e),(false,p.b,p.c),(false,p.a,p.d),(true,p.f-p.d,p.f)]
def value (t : Cell) : List Mark → Int
  | [] => 0
  | m::ms => step t m + value t ms

theorem value_add (t : Cell) (l r : List Mark) :
    value t (l ++ r) = value t l + value t r := by
  induction l with
  | nil => simp [value]
  | cons u l ih => simp only [List.cons_append, value, ih]; omega

theorem value_perm (t : Cell) {l r : List Mark} (h : l.Perm r) :
    value t l = value t r := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [value, ih]
  | swap => simp only [value]; omega
  | trans _ _ ih jh => exact ih.trans jh

private theorem threshold (a b c e : Int) (t : Cell) (l : a+c ≤ e) (u : e ≤ b+c) :
    step t (true,a,e) + step t (false,e-c,c)
      - step t (true,e-c,e) - step t (false,b,c) =
      if a ≤ t.x ∧ t.x < b ∧ c ≤ t.y ∧ e ≤ t.z then 1 else 0 := by
  have h := t.low
  have g := t.high
  simp only [step, Bool.false_eq_true, if_true, if_false]
  grind

private theorem upper (a b d f : Int) (t : Cell) (l : a+d ≤ f) (u : f ≤ b+d) :
    step t (false,a,d) + step t (true,f-d,f)
      - step t (false,f-d,d) - step t (true,b,f) =
      if a ≤ t.x ∧ t.x < b ∧ (d ≤ t.y ∨ f ≤ t.z) then 1 else 0 := by
  have h := t.low
  have g := t.high
  simp only [step, Bool.false_eq_true, if_true, if_false]
  grind

theorem value_box (p : Box) (t : Cell) (h : p.ok) :
    value t (pos p) - value t (neg p) = p.ind t := by
  rcases h with ⟨_,_,_,a,_,b,c,_,d⟩
  have L := threshold p.a p.b p.c p.e t a b
  have U := upper p.a p.b p.d p.f t c d
  have h := t.low
  have g := t.high
  simp only [value, pos, neg, Box.ind, Box.has]
  split at L <;> split at U <;> split <;> omega

theorem value_many (t : Cell) (ps : List Box) (h : ∀ p ∈ ps, Box.ok p) :
    value t (ps.flatMap pos) - value t (ps.flatMap neg) = mass t ps := by
  induction ps with
  | nil => simp [value,mass]
  | cons p ps ih =>
    rw [List.forall_mem_cons] at h
    simp only [List.flatMap_cons, value_add, mass]
    have hp := value_box p t h.1
    have hi := ih h.2
    omega

def Balanced (p : Box) (ps : List Box) : Prop :=
  order markLe 12 (ps.flatMap pos ++ neg p) =
    order markLe 12 (ps.flatMap neg ++ pos p)
instance (p : Box) (ps : List Box) : Decidable (Balanced p ps) := by
  unfold Balanced; infer_instance

theorem balanced_covers {p : Box} {ps : List Box}
    (hp : p.ok) (hs : ∀ s ∈ ps, Box.ok s) (h : Balanced p ps) : Covers p ps := by
  intro t
  unfold Balanced at h
  have H := value_perm t (((order_perm markLe 12 _).symm.trans (List.Perm.of_eq h)).trans
    (order_perm markLe 12 _))
  rw [value_add, value_add] at H
  have I := value_many t ps hs
  have J := value_box p t hp
  omega

/-- Strip-coordinate formulation of a perfect dissection. -/
structure Perfect (s : Int) (k : Nat) (ps : List Box) : Prop where
  side : 0 < s
  nontrivial : 2 ≤ k
  count : ps.length = k
  valid : ∀ p ∈ ps, Box.ok p
  area : ∀ p ∈ ps, p.area * (k : Int) = 6*s*s
  unique : (ps.map Box.spectrum).Nodup
  covers : Covers (hex s) ps

def rowOK (s : Int) (k : Nat) (p : Box) : Bool :=
  decide (p.ok ∧ p.area * (k : Int) = 6*s*s)
theorem fromCert {s : Int} {k : Nat} {ps : List Box}
    (size : 0 < s ∧ 2 ≤ k ∧ ps.length = k)
    (valid : ps.all (rowOK s k) = true)
    (diff : (ps.map Box.spectrum).Nodup)
    (bal : Balanced (hex s) ps) : Perfect s k ps := by
  have h : ∀ p ∈ ps, p.ok ∧ p.area * (k : Int) = 6*s*s := by
    simpa [rowOK] using List.all_eq_true.mp valid
  have o : ∀ p ∈ ps, p.ok := fun p h' => (h p h').1
  exact ⟨size.1,size.2.1,size.2.2, o, fun p h' => (h p h').2, diff,
    balanced_covers (by simp only [hex,Box.ok]; omega) o bal⟩

end Poly
