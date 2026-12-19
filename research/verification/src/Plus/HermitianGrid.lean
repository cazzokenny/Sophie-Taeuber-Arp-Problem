import Plus.HermitianTrace
import Poly.Widths
open Poly
open Std Lean.Grind
namespace Shape24
set_option maxHeartbeats 2500000
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
attribute [local instance] Semiring.natCast Ring.intCast
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false

variable {p q : Box}
def grid (p : Box) : H Rat :=
  ⟨X p,Y p,((Poly.L p:Rat)+Poly.R p)/2,((Poly.L p:Rat)-Poly.R p)/2⟩
theorem measurements (p : Box) :
    (grid p).s=X p ∧ (grid p).t=Y p ∧ (grid p).r=Z p ∧
    (grid p).u+(grid p).v=Poly.L p ∧ (grid p).u-(grid p).v=Poly.R p ∧
    2*(grid p).det=p.area := by
  simp only [grid,H.det,H.r,X,Y,Z,Poly.L,Poly.R,Box.area,Rat.intCast_add,Rat.intCast_sub,
    Rat.intCast_pow,Rat.intCast_mul,Rat.intCast_ofNat]
  grind
theorem valid (g : p.ok) (b : 0<p.area) : (grid p).Tile := by
  obtain ⟨i,j,_,r,t,w⟩ := measurements p
  have z := Rat.intCast_pos.mpr b
  have a : 0<(grid p).det := by grind
  simp only [H.Tile,H.Pos,r,t,i,j,Poly.L,Poly.R,X,Y,Rat.intCast_pos,Rat.intCast_le_intCast,
    Rat.intCast_nonneg,a,and_true]
  unfold Box.ok at g;omega
theorem gridMove (p : Box) (x y : Int) : grid (move p x y)=grid p := by
  simp only [grid,move,X,Y,Poly.L,Poly.R,Rat.intCast_add,Rat.intCast_sub,H.mk.injEq];grind
theorem gridMirror (p : Box) : grid (mirror p)=(grid p).swap := by
  simp only [grid,H.swap,mirror,X,Y,Poly.L,Poly.R,Rat.intCast_add,Rat.intCast_sub,H.mk.injEq];grind
theorem gridTurn (p : Box) : grid (turn p)=(grid p).swap.third.conj := by
  simp only [grid,H.swap,H.third,H.conj,H.r,turn,X,Y,Poly.L,Poly.R,Rat.intCast_add,
    Rat.intCast_sub,Rat.intCast_neg,H.mk.injEq];grind
theorem gridHalf (p : Box) : grid (turn (turn (turn p)))=(grid p).conj := by
  rw [gridTurn,gridTurn,gridTurn]
  simp only [H.conj,H.third,H.swap,H.r,H.mk.injEq];grind
theorem gridThird (p : Box) :
    grid (turn (turn (turn (turn (mirror p)))))=(grid p).third := by
  rw [gridHalf,gridTurn,gridMirror]
  simp only [H.conj,H.third,H.swap,H.r,H.mk.injEq];grind
theorem fromGrid (a : Poly.Cong p q) : Cong (grid p) (grid q) := by
  induction a with
  | refl => exact .refl _
  | move => rw [gridMove];exact .refl _
  | turn => rw [gridTurn];exact .trans (.st _) (.trans (.tr _) (.half _))
  | mirror => rw [gridMirror];exact .st _
  | trans _ _ a b => exact a.trans b
  | symm _ a => exact a.symm

def Lift (h k : H Rat) := ∀ p, grid p=h → ∃ q,Poly.Cong p q ∧ grid q=k
theorem Lift.trans {h k l : H Rat} (a : Lift h k) (b : Lift k l) : Lift h l := by
  intro p t;obtain ⟨m,g,r⟩ := a p t;obtain ⟨q,f,z⟩ := b m r
  exact ⟨q,g.trans f,z⟩
theorem lifting {h k : H Rat} (u : Cong h k) : Lift h k ∧ Lift k h := by
  have invol (f : H Rat → H Rat) (e : ∀ h,f (f h)=h)
      (w : ∀ h,Lift h (f h)) (h : H Rat) : Lift h (f h) ∧ Lift (f h) h := by
    have := w (f h);rw [e] at this;exact ⟨w h,this⟩
  induction u with
  | refl h =>
    have r : Lift h h := fun p t => ⟨p,.refl p,t⟩
    exact ⟨r,r⟩
  | st h =>
    apply invol H.swap (fun h => rfl)
    rintro _ p rfl;exact ⟨_,.mirror _,gridMirror p⟩
  | tr h =>
    apply invol H.third (by intro x;cases x;simp only [H.third,H.r,H.mk.injEq];grind)
    rintro _ p rfl
    exact ⟨_,.trans (.mirror _) (.trans (.turn _) (.trans (.turn _) (.trans (.turn _) (.turn _)))),gridThird p⟩
  | half h =>
    apply invol H.conj twice
    rintro _ p rfl
    exact ⟨_,.trans (.turn _) (.trans (.turn _) (.turn _)),gridHalf p⟩
  | trans _ _ a b => exact ⟨a.1.trans b.1,b.2.trans a.2⟩
  | symm _ a => exact ⟨a.2,a.1⟩

theorem equalGrid (g : grid p=grid q) : Poly.Cong p q := by
  have a := measurements p;have b := measurements q
  rw [g] at a
  apply alignedDims <;> apply Rat.intCast_inj.mp <;> grind

theorem gridClassification (a : p.ok) (b : q.ok) (e : 0<p.area) (f : 0<q.area) :
    Poly.Cong p q ↔ Rel (grid p) (grid q) := by
  rw [←classification (valid a e) (valid b f)]
  refine ⟨fromGrid,?_⟩
  intro h
  obtain ⟨_,u,v⟩ := (lifting h).1 _ rfl
  exact u.trans (equalGrid v)
#print axioms gridClassification
end Shape24
