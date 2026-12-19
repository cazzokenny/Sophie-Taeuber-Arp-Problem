import Plus.CrownTangent
open Std Lean.Grind Perim08 Boundary36 Poly.Spectrum LinearProof
namespace Cut08
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
variable {I J T R : Type}
/-- The scalar mode transfers load between the two reference tiles.
    Remaining coordinates move load from a tile to its own reference. -/
abbrev Coord (I J : Type) := Option (Sum I J)
abbrev Load (I J : Type) := Coord I J → Rat
def left (x : Load I J) (i : I) := x (some (.inl i))
def right (x : Load I J) (j : J) := x (some (.inr j))

def combine (t : Rat) (u : I → Rat) (v : J → Rat) : Load I J
  | none => t
  | some (.inl i) => u i
  | some (.inr j) => v j

/-- Entries are signed sums of the six slot lengths. -/
def signed (w s : Face Rat) := w.a*s.a+w.b*s.b+w.c*s.c+w.d*s.d+w.e*s.e+w.f*s.f
def flow (l : List T) (r : R → T → Face Rat) (v : T → Face Rat) :=
  fun j => total (fun i => signed (r j i) (v i).lens) l

theorem noFlow {l : List T} {v : T → Face Rat} (r : R → T → Face Rat) (h : frozen l v)
    (j : R) : flow l r v j=0 := by
  apply sumZero
  intro i m
  obtain ⟨a,b,c,d,e,f⟩ := h i m
  simp only [signed,a,b,c,d,e,f];grind

def evalRow (cols : List R) (u v : R → Rat) :=
  total (fun i => u i*v i) cols

theorem rowAdd (l : List R) (u f g h : R → Rat) (e : ∀i,h i=f i+g i) :
    evalRow l u h=evalRow l u f+evalRow l u g := by
  unfold evalRow
  induction l with
  | nil => rw [total,total,total];grind
  | cons i l ih => rw [total,total,total,e,ih];grind

theorem rowNil (l : List R) (u h : R → Rat) (e : ∀i,h i=0) :
    evalRow l u h=0 :=
  sumZero fun i _ => by rw [e];grind

/-- Complementary load responses on the two groups. -/
structure Plan (I J T R : Type) where
  sideI : List T
  sideJ : List T
  bank : R → T → Face Rat
  actual : T → Face Rat
  U : Load I J → T → Face Rat
  V : Load I J → T → Face Rat
  posU : Load I J → R → Rat
  posV : Load I J → R → Rat

variable (g : Plan I J T R)
def Plan.bu (x : Load I J) := flow g.sideI g.bank (g.U x)
def Plan.bv (x : Load I J) := flow g.sideI g.bank (g.V x)
def Plan.cNull (u : I → Rat) := frozen g.sideJ (g.U (combine 0 u (fun _ => 0)))
def Plan.dNull (v : J → Rat) := frozen g.sideI (g.V (combine 0 (fun _ => 0) v))
end Cut08
