import Plus.CutGap
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point
open Two20 hiding high
namespace Cut20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}


def firstX (s y : Int) := max (-s) (-s-y)
def lastX (s y : Int) := min s (s-y)
structure Line (s y : Int) (F : Int → Int) : Prop extends Tape s F where
  initial : F (firstX s y)=0
  final : F (lastX s y)=F s

theorem asLine (a : -s≤y) (b : y≤s) (m : Tape s F)
    (f : ∀ n,-s≤n → n<s → (n+y< -s ∨ s≤n+y) → F (n+1)=F n) : Line s y F := by
  have := m.start
  have u := span (f:=F) (show -s≤firstX s y by unfold firstX;omega) (by
    intro i j k;unfold firstX at k;apply f i j (by omega);omega)
  have v := span (f:=F) (show lastX s y≤s by unfold lastX;omega) (by
    intro i j k;unfold lastX at j;apply f i (by omega) k;omega)
  exact ⟨m,u.trans this,v.symm⟩

theorem lines (H : Data p s k ps C D) (a : -s≤y) (b : y≤s) :
    Line s y (U ps s y) ∧ Line s y (V ps s y) := by
  obtain ⟨i,j⟩ := rows H y
  constructor
  · apply asLine a b i
    intro n w _ e
    have v := bits H (above n (n+y))
    have g : (hex s).ind (above n (n+y))=0 := if_neg (by simp only [Box.has,hex,above];omega)
    rw [(Path20.next w ps y).1];omega
  apply asLine a b j
  intro n w _ e
  have v := bits H (below n (n+y))
  have g : (hex s).ind (below n (n+y))=0 := if_neg (by simp only [Box.has,hex,below];omega)
  rw [(Path20.next w ps y).2];omega

theorem highLine (H : Data p s k ps C D) (a : -s≤y) (b : y≤s) :
    Line s y (high ps s y) := by
  by_cases e : y=s
  · subst y
    have := H.g.side
    refine ⟨upperTape H _,?_,?_⟩ <;> simp only [high,if_true,firstX,lastX,clip] <;> omega
  rw [high,if_neg e];exact (lines H a b).1

variable (B : Bands p s k ps C D L R)
include B

theorem fits (m : q∈ps) (v : ¬moves q) (h : Point q x z) :
    L-s≤x ∧ x≤s-R ∧ L-s≤z ∧ z≤s-R := by
  have j := (same B m v h).mpr (safeAll B m v)
  have w := limits B.g m;unfold Point at h
  have f := highLine B.toData (y:=z-x) (by omega) (by omega)
  have a := f.slope (a:=firstX s (z-x)) (b:=x)
    (by unfold firstX;omega) (by unfold firstX;omega) (by omega)
  have b := f.slope (a:=x) (b:=lastX s (z-x))
    (by omega) (by unfold lastX;omega) (by unfold lastX;omega)
  rw [f.initial] at a;rw [f.final] at b
  unfold safe mid at j;unfold firstX at a;unfold lastX at b;omega

def inner (s L R : Int) (q : Box) := L-s≤q.a ∧ q.b≤s-R ∧ L-s≤q.e ∧ q.f≤s-R

theorem innerFixed (m : q∈ps) (v : ¬moves q) : inner s L R q := by
  have b := B.g.ok _ m;unfold Box.ok at b
  have a := fits B m v (x:=q.a) (z:=q.e) (by unfold Point;omega)
  have u := fits B m v (x:=q.b) (z:=q.f) (by unfold Point;omega)
  unfold inner;omega

theorem innerCaps : inner s L R C ∧ inner s L R D := by
  obtain ⟨i,j⟩ := off B.e B.g
  obtain ⟨u,v⟩ := inPair B.e
  exact ⟨innerFixed B u i,innerFixed B v j⟩

theorem full {c : Cell} (m : (hex s).has c)
    (o : c.x<L-s ∨ c.z<L-s ∨ s-R≤c.x ∨ s-R≤c.z) :
    agg (visit c) ps=1 := by
  have f (K : List Box) (u : ∀ q∈K,q∈ps) : agg (visit c) K=mass c K := by
    induction K with
    | nil => rfl
    | cons q K ih =>
      rw [List.forall_mem_cons] at u
      rw [agg,mass,ih u.2,visit]
      split
      · rfl
      next i =>
        have a := innerFixed B u.1 i;unfold inner at a
        rw [show q.ind c=0 from if_neg (by unfold Box.has;omega)]
  rw [f ps (fun _ a => a),B.g.cover,Box.ind,if_pos m]
end Cut20
