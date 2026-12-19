import Poly.Cells
namespace Poly
/-! The strip convention counts both orientations of elementary triangles.
In column x the row index y+z-x runs through consecutive integers. -/
def lower (p : Box) (x : Int) := max (2*p.c) (2*(p.e-x)-1)
def upper (p : Box) (x : Int) := min (2*p.d) (2*(p.f-x)-1)
theorem column (p : Box) (t : Cell) : p.has t ↔
    p.a ≤ t.x ∧ t.x < p.b ∧ lower p t.x ≤ t.y+t.z-t.x ∧ t.y+t.z-t.x < upper p t.x := by
  have := t.low
  have := t.high
  unfold Box.has lower upper
  omega

def atRow (x r : Int) : Cell := ⟨x,r/2,x+(r+1)/2,by omega,by omega⟩
theorem row_inverse (x r : Int) :
    (atRow x r).y + (atRow x r).z - x = r := by simp only [atRow]; omega
theorem cell_inverse (t : Cell) : atRow t.x (t.y+t.z-t.x) = t := by
  cases t
  simp only [atRow, Cell.mk.injEq]; grind

theorem column_length {p : Box} (h : p.ok) {x : Int} (hx : p.a ≤ x ∧ x < p.b) :
    0 ≤ upper p x - lower p x := by
  unfold Box.ok at h
  unfold upper lower
  omega

def cellsInColumns (p : Box) : Nat → Int
  | 0 => 0
  | n+1 => cellsInColumns p n + (upper p (p.a+n) - lower p (p.a+n))

def primitive (p : Box) (x : Int) : Int :=
  2*x*(p.d-p.c) + (max 0 (p.e-p.c-x))^2 - (max 0 (x+p.d-p.f))^2

private theorem slope (z : Int) :
    (max 0 (z+1))^2 - (max 0 z)^2 = max 0 (2*z+1) := by
  by_cases h : z < 0
  · rw [Int.max_eq_left (by omega), Int.max_eq_left (by omega), Int.max_eq_left (by omega)]
    decide
  · rw [Int.max_eq_right (by omega), Int.max_eq_right (by omega), Int.max_eq_right (by omega)]
    grind

theorem step_area (p : Box) (x : Int) :
    upper p x - lower p x = primitive p (x+1) - primitive p x := by
  have u := slope (x+p.d-p.f)
  have l := slope (p.e-p.c-(x+1))
  rw [show x+p.d-p.f+1=x+1+p.d-p.f by omega] at u
  rw [show p.e-p.c-(x+1)+1=p.e-p.c-x by omega] at l
  have a : upper p x = 2*p.d - max 0 (2*(x+p.d-p.f)+1) := by unfold upper; omega
  have b : lower p x = 2*p.c + max 0 (2*(p.e-p.c-(x+1))+1) := by unfold lower; omega
  rw [a,b,← u,← l]
  unfold primitive
  grind

theorem telescope (p : Box) (n : Nat) :
    cellsInColumns p n = primitive p (p.a+n) - primitive p p.a := by
  induction n with
  | zero => simp [cellsInColumns]
  | succ n ih =>
    rw [cellsInColumns, ih, step_area,Int.natCast_succ,← Int.add_assoc]; omega

theorem count_area (p : Box) (h : p.ok) :
    cellsInColumns p (p.b-p.a).toNat = p.area := by
  unfold Box.ok at h
  rw [telescope, show p.a+((p.b-p.a).toNat : Int)=p.b by omega]
  unfold primitive Box.area
  rw [Int.max_eq_left (by omega), Int.max_eq_right (by omega),
      Int.max_eq_right (by omega), Int.max_eq_left (by omega)]
  grind

/-- The integral support action of translations, rotation through 60 degrees and reflection. -/
def move (p : Box) (x y : Int) : Box :=
  ⟨p.a+x,p.b+x,p.c+y,p.d+y,p.e+x+y,p.f+x+y⟩
def turn (p : Box) : Box := ⟨-p.d,-p.c,p.e,p.f,p.a,p.b⟩
def mirror (p : Box) : Box := ⟨p.c,p.d,p.a,p.b,p.e,p.f⟩
inductive Cong : Box → Box → Prop where
  | refl (p) : Cong p p
  | move (p x y) : Cong p (Poly.move p x y)
  | turn (p) : Cong p (Poly.turn p)
  | mirror (p) : Cong p (Poly.mirror p)
  | trans {p q r} : Cong p q → Cong q r → Cong p r
  | symm {p q} : Cong p q → Cong q p

theorem Cong.eqKey {p q : Box} (h : Cong p q) : p.spectrum = q.spectrum := by
  induction h with
  | refl => rfl
  | move => simp only [Box.spectrum, Poly.move]; grind
  | turn => simp only [Box.spectrum, Poly.turn]; grind
  | mirror => simp only [Box.spectrum, Poly.mirror]; grind
  | trans _ _ ih jh => exact ih.trans jh
  | symm _ ih => exact ih.symm

theorem Perfect.noRepetition {s k ps} (h : Perfect s k ps) :
    ps.Pairwise (fun a b => ¬ Cong a b) := by
  have z := h.unique
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map] at z
  exact z.imp (fun ne eq => ne eq.eqKey)

theorem Perfect.equalCounts {s k ps} (h : Perfect s k ps) :
    ∀ p ∈ ps, cellsInColumns p (p.b-p.a).toNat * (k : Int) = 6*s*s := by
  intro p hp
  rw [count_area p (h.valid p hp)]
  exact h.area p hp

#print axioms count_area
#print axioms Perfect.noRepetition
#print axioms Perfect.equalCounts
end Poly
