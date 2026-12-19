import Plus.BorderMoment
open Poly Poly.Edge Rail20
namespace Border19
set_option maxHeartbeats 3300000
set_option linter.unusedSectionVars false
variable {p m : Nat} {s k t a b x y u v r z i j n w : Int} {ps ds : List Box} {q C D : Box} {c : Cell}
variable {up : Bool}


def team (up : Bool) (ps : List Box) := ps.filter (fun q => decide (kind up q))

theorem teamMem : q∈team up ps ↔ q∈ps ∧ kind up q := by simp [team]

theorem addTax (up : Bool) (ps : List Box) (s k : Int) :
    agg (fun q => gap up q+tax up s k*loss q) ps=
      agg (gap up) ps+tax up s k*agg loss ps := by
  induction ps with
  | nil => simp [agg]
  | cons q l ih => rw [agg,agg,agg,ih];grind

theorem gapList (up : Bool) (ps : List Box) :
    agg (gap up) ps=agg Box.area ps-2*agg (M (face up)) ps := by
  induction ps with
  | nil => rfl
  | cons q l ih => rw [agg,agg,agg,ih,gap];omega

theorem bill (ps : List Box) (up : Bool) : agg (pay up) ps=agg Box.area (team up ps) := by
  induction ps with
  | nil => rfl
  | cons q l ih =>
    unfold team at ih ⊢
    by_cases v : kind up q <;> simp [agg,pay,v] at ih ⊢ <;> grind

variable (H : Setup p m s k t ps)
include H

theorem budget (up : Bool) : agg Box.area (team up ps)≤2*s^2+2*k^2 := by
  have x := (leAgg (F:=pay up) (G:=fun q => gap up q+tax up s k*loss q)
    (ps:=ps) (fun _ h => localTax H h up)).1
  rw [addTax,netLoss H,bill] at x
  have e := gapList up (tiles s k t ps)
  have y := H.grid.side
  rw [Few.areaSum (by simp only [hex,Box.ok];omega) H.grid.ok H.grid.cover,
      (moments y H.grid.ok H.grid.cover (face up)).1,tiles,agg] at e
  rw [show (hex s).area=6*s^2 by simp [hex,Box.area];grind] at e
  have := gapPin s k t
  cases up <;> simp only [tax,Bool.false_eq_true,↓reduceIte] at x <;>
    have := Int.mul_pos (short H).1 (short H).1 <;> grind

theorem exactCost (up : Bool) :
    (p:Int)*agg Box.area (team up ps)=6*(team up ps).length*s^2 := by
  have f (l : List Box) (v : ∀ q∈l,q∈ps) :
      (p:Int)*agg Box.area l=6*l.length*s^2 := by
    induction l with
    | nil => simp [agg]
    | cons q l ih =>
      rw [List.forall_mem_cons] at v
      rw [agg,Int.mul_add,ih v.2,area H v.1,List.length_cons,Int.natCast_succ]
      grind
  exact f _ (fun _ n => (teamMem.mp n).1)

theorem upperCount (up : Bool) : (team up ps).length≤m := by
  have a := H.size;have b := H.grid.side
  have v := Int.mul_le_mul_of_nonneg_left (budget H up) (show 0≤(p:Int) by omega)
  rw [exactCost H] at v
  have c := cheap H
  have i := congrArg (fun x => 2*x*s) H.unit;dsimp only at i
  by_cases h : (team up ps).length≤m
  · exact h
  have z := Int.mul_le_mul_of_nonneg_right
    (show (6:Int)*((m:Int)+1)≤6*((team up ps).length:Int) by omega)
    (show 0≤s^2 by have := Int.mul_pos H.grid.side H.grid.side;grind)
  grind

theorem areaLimit (up : Bool) : agg Box.area (team up ps)≤2*(s-k)*s := by
  have a := H.size; have i := H.unit;have t := upperCount H up
  apply Int.le_of_mul_le_mul_left _ (show (0:Int)<p by omega)
  rw [exactCost H]
  have v := Int.mul_le_mul_of_nonneg_right
    (show 6*((team up ps).length:Int)≤6*(m:Int) by omega)
    (show 0≤s^2 by have := Int.mul_pos H.grid.side H.grid.side;grind)
  rw [show (p:Int)*(2*(s-k)*s)=2*((p:Int)*(s-k))*s by grind,i];grind

end Border19
