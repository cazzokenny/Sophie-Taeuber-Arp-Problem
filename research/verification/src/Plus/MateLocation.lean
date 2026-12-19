import Plus.MateShapes
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
open Cut20
open Join20
namespace Mate20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}

variable {N : Nat} {top : Bool} {d : Box}

variable {l : List Box} {P : Nat} {A B E₀ : Rat} {F₁ G₁ : Int → Rat}


/-- A horizontal parallelogram has sides breadth and height. A
parallelogram without horizontal edges has its spans in x and z.
In each chart the two generators meet at 60 or 120 degrees. -/
def copyOf (p N : Nat) (s : Int) (first : Bool) (q : Box) :=
  (moves q ∧ target p N first (spanR s (breadth q)) (spanR s (q.d-q.c))) ∨
  (still q ∧ target p N first (spanR s (q.b-q.a)) (spanR s (q.f-q.e)))

def positiveSpan (p : Nat) (s : Int) (ps : List Box) :=
  ∀ q∈center ps,still q → tiny (p+2) (spanR s (q.b-q.a)) ∨ tiny (p+2) (spanR s (q.f-q.e))

/-- The two stated non-unit alternatives each suffice. Here we only
use the positive component, and allow the choice to vary by tile. -/
def conditionE (p : Nat) (s : Int) (ps : List Box) :=
  Mate20.seam ps ∨ positiveSpan p s ps

theorem apartAtTwin (l : 3≤N) (h : p=3*N+2) (twin : IsPrime (p+2))
    (f : target p N top A B) : ¬tiny (p+2) A ∧ ¬tiny (p+2) B := by
  have b : Large (p+2) := ⟨twin,by omega⟩
  have r := stretchPositive l h
  have v : O (p+2) (W p N)⁻¹ := by
    unfold W
    rw [Rect.invert (Rect.natnz (by omega)) (by have := Rat.inv_pos.mpr (Rat.natCast_pos.mpr (show 0<p by omega));grind),Rat.inv_inv]
    exact (Rect.less twin (by omega) (by omega)).mul (O.natural _ _)
  have e : ¬tiny (p+2) (W p N*leg N top) := by
    have a := positive l top
    apply notTiny b (Rat.mul_pos r a)
    rw [Rect.invert (by grind) (by grind)]
    exact v.mul (regularLeg l twin (by omega) top).2
  have z := notTiny b (positive l (!top)) (regularLeg l twin (by omega) (!top)).2
  rcases f with ⟨x,y⟩|⟨x,y⟩ <;> grind

theorem noIntersection (l : 3≤N) (h : p=3*N+2) (hp : IsPrime p)
    (f : target p N true A B) (g : target p N false A B) : False := by
  have i := (regularLeg l hp (by omega) true).1
  have j := (regularLeg l hp (by omega) false).1
  have u := stretchTest l h (positive l true) (regularLeg l hp (by omega) true).2
  have v := stretchTest l h (positive l false) (regularLeg l hp (by omega) false).2
  have := differentLegs l
  simp only [target,samePair,Bool.not_true,Bool.not_false] at f g;grind

variable (H : Frame p N s k t ps C D)
include H

theorem locate (c : conditionE p s ps) (m : q∈ps) (f : copyOf p N s top q) :
    moves q ∧ target p N top (spanR s (breadth q)) (spanR s (q.d-q.c)) := by
  rcases f with g|⟨v,j⟩
  · exact g
  have i := coreMem.mpr ⟨m,(Rail20.separate (H.grid.ok _ m)).2 v⟩
  have z := apartAtTwin H.lower H.count H.twin j
  rcases c with h|h
  · have := seamPole H h i;grind
  have := h _ i v;grind

theorem noOverlap (m : q∈ps) (f : copyOf p N s true q) (g : copyOf p N s false q) : False := by
  have z := (Rail20.separate (H.grid.ok _ m)).2
  rcases f with ⟨a,i⟩|⟨a,i⟩ <;> rcases g with ⟨b,j⟩|⟨b,j⟩
  · exact noIntersection H.lower H.count H.prime i j
  · exact z b a
  · exact z a b
  exact noIntersection H.lower H.count H.prime i j
end Mate20
