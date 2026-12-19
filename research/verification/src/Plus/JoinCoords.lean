import Plus.JoinFrame
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
open Cut20
namespace Join20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}

variable {N : Nat} {top : Bool} {d : Box}

variable (J : Assembly p N s k t ps)
include J


/-- A column below the equator uses the other coordinate. Left and
right ranges meet at t without duplicating a unit cell. -/
def atCell (s k t : Int) (top : Bool) (x y : Int) : Cell :=
  let h := if top then y else y-s
  let u := if x<t then x-s else x+k
  let j := if (decide (x<t))=top then u else u-h
  above j (j+h)

theorem image (top : Bool) (a : 0≤x) (b : x<s-k) (c : 0≤y) (d : y<s) :
    (hex s).has (atCell s k t top x y) ∧ ¬(coreBox s k t).has (atCell s k t top x y) := by
  have := J.gap;have := J.start;have := J.stop
  cases top <;> simp [Box.has,atCell,coreBox,hex,above] <;> grind

omit J in
theorem inCore (w : Core s k t q) {c : Cell} (a : q.has c) (h : (hex s).has c) :
    (coreBox s k t).has c := by
  simp only [Core,Box.has,coreBox,hex] at *;omega

theorem pullX (m : q∈ps) (a : 0≤x) (b : x<s-k) (c : 0≤y) (d : y<s)
    (v : alongX q) (f : (q.b≤t-s ∧ 0≤q.c) ∨ (t+k≤q.a ∧ q.d≤0)) :
    q.has (atCell s k t top x y) ↔ takePart top q=true ∧ hits s k t q x y := by
  have := limits J.grid m
  have o := J.grid.ok _ m;unfold Box.ok at o
  have := J.gap;have := J.start;have := J.stop
  have g : moves q := .inl v
  rw [taken];unfold hits left breadth
  simp only [if_pos v]
  unfold alongX at v
  cases top <;> simp [Box.has,atCell,above,base,band,g] <;> grind

theorem pullZ (m : q∈ps) (a : 0≤x) (b : x<s-k) (c : 0≤y) (d : y<s)
    (v : alongZ q) (f : (q.f≤t-s ∧ q.d≤0) ∨ (t+k≤q.e ∧ 0≤q.c)) :
    q.has (atCell s k t top x y) ↔ takePart top q=true ∧ hits s k t q x y := by
  have := limits J.grid m
  have o := J.grid.ok _ m;have nv : ¬alongX q := fun h => (Rail20.separate o).1 h v
  unfold Box.ok at o
  have := J.gap;have := J.start;have := J.stop
  have g : moves q := .inr v
  rw [taken];unfold hits left breadth
  simp only [if_neg nv]
  unfold alongZ at v
  cases top <;> simp [Box.has,atCell,above,base,band,g] <;> grind

theorem pull (m : q∈ps) (a : 0≤x) (b : x<s-k) (c : 0≤y) (d : y<s) :
    q.has (atCell s k t top x y) ↔ takePart top q=true ∧ hits s k t q x y := by
  rcases J.loc _ m with ⟨u,v⟩|⟨i,j⟩|⟨i,j⟩
  · have g := image J top a b c d
    exact ⟨fun h => (g.2 (inCore v h g.1)).elim,fun h => (u (taken.mp h.1).1).elim⟩
  · exact pullX J m a b c d i j
  exact pullZ J m a b c d i j
end Join20
