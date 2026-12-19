import Plus.MateSeam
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


/-- R is the product of (d-1)/d at odd weights from 3 through N.
The order flag selects F₁ or F₂ before forgetting the order of sides. -/
def leg (N : Nat) (first : Bool) : Rat :=
  if first then Rect.terminal (N-1) else ((N:Rat)*Rect.terminal (N-1))⁻¹
def W (p N : Nat) := ((3*N:Nat):Rat)*(p:Rat)⁻¹
def samePair (x y a b : Rat) := (x=a ∧ y=b) ∨ (x=b ∧ y=a)
def target (p N : Nat) (first : Bool) (x y : Rat) :=
  samePair x y (W p N*leg N first) (leg N (!first))

theorem positive (l : 3≤N) (f : Bool) : 0<leg N f := by
  have i := Rect.terminalPos (N-1)
  have j := Rat.natCast_pos.mpr (show 0<N by omega)
  unfold leg;split
  · exact i
  exact Rat.inv_pos.mpr (Rat.mul_pos j i)

theorem regularLeg (l : 3≤N) (h : IsPrime P) (v : N<P) (f : Bool) :
    O P (leg N f) ∧ O P (leg N f)⁻¹ := by
  have w := Rect.terminalUnit (n:=N-1) h (by omega)
  unfold leg;split
  · exact w
  rw [Rat.inv_inv]
  refine ⟨?_,(O.natural P N).mul w.1⟩
  rw [Rect.invert (Rect.natnz (by omega)) (by have := Rect.terminalPos (N-1);grind)]
  exact (Rect.less h (by omega) v).mul w.2

theorem differentLegs (l : 3≤N) : leg N true≠leg N false := by
  intro i
  have e : Rect.terminal (N-1)=((N:Rat)*Rect.terminal (N-1))⁻¹ := i
  have a := Rect.terminalEven N l
  have b : tiny 2 (Rect.terminal (N-1)) := by
    refine ⟨_,a,?_⟩
    rw [show ((2:Nat):Rat)=2 by decide]
    have y := Rat.mul_inv_cancel (2:Rat) (by decide)
    calc
      _ = Rect.terminal (N-1)*(2*(2:Rat)⁻¹) := by rw [y];grind
      _ = _ := by grind
  have q := b.mul ((O.natural 2 N).mul b.reg)
  have v : 0<(N:Rat)*Rect.terminal (N-1) :=
    Rat.mul_pos (Rat.natCast_pos.mpr (by omega)) (Rect.terminalPos _)
  have j : tiny 2 ((1:Nat):Rat) := by
    apply q.change
    calc
      _ = ((N:Rat)*Rect.terminal (N-1))⁻¹*(N*Rect.terminal (N-1)) :=
        congrArg (fun x : Rat => x*(N*Rect.terminal (N-1))) e
      _ = _ := by rw [Rat.inv_mul_cancel _ (by grind)];decide
  exact (by decide : ¬2∣1) j.divides

theorem notTiny (l : Large P) (v : 0<A) (o : O P A⁻¹) : ¬tiny P A := by
  intro e
  apply l.one
  exact (e.mul o).change (Rat.mul_inv_cancel _ (by grind))

theorem stretchPole (l : 3≤N) (h : p=3*N+2) : ¬O p (W p N) := by
  intro j
  have r : tiny p ((3*N:Nat):Rat) := by
    apply (tiny.of j).change
    unfold W
    have k := Rat.mul_inv_cancel (p:Rat) (Rect.natnz (by omega))
    calc
      _ = ((3*N:Nat):Rat)*(p*(p:Rat)⁻¹) := by grind
      _ = _ := by rw [k];grind
  exact Junction.nondiv (by omega) (by omega) r.divides

theorem stretchTest (l : 3≤N) (h : p=3*N+2) (a : 0<A) (b : O p A⁻¹) :
    ¬O p (W p N*A) := by
  intro e
  apply stretchPole l h
  apply (e.mul b).change
  rw [Rat.mul_assoc,Rat.mul_inv_cancel _ (by grind),Rat.mul_one]

theorem stretchPositive (l : 3≤N) (h : p=3*N+2) : 0<W p N :=
  Rat.mul_pos (Rat.natCast_pos.mpr (by omega)) (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega)))

theorem ordered (l : 3≤N) (h : p=3*N+2) (hp : IsPrime p)
    (o : O p B) (r : target p N top A B) : A=W p N*leg N top ∧ B=leg N (!top) := by
  rcases r with j|⟨_,y⟩
  · exact j
  rw [y] at o
  exact (stretchTest l h (positive l _) (regularLeg l hp (by omega) _).2 o).elim
end Mate20
