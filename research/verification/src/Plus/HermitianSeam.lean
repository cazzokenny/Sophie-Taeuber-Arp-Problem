import Plus.HermitianEnergy
open Poly Poly.Edge
namespace Shape24
set_option maxHeartbeats 2000000
variable {s : Int} {k : Nat} {ps : List Box}

theorem doubled (ps : List Box) : 2*areas ps=(agg Box.area ps:Rat) := by
  induction ps with
  | nil => simp only [agg,areas,Rat.intCast_ofNat];grind
  | cons p ps ih =>
    have := measurements p
    simp only [agg,areas,Rat.intCast_add];grind

theorem board (p : Dissection s k ps) : areas ps=3*(s:Rat)^2 := by
  have g := HalfNet.whole p
  have t := doubled ps
  rw [Few.areaSum g.valid g.ok g.cover] at t
  have u : (hex s).area=6*s^2 := by simp only [hex,Box.area];grind
  rw [u,Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_pow] at t;grind

theorem separated (p : Dissection s k ps) :
    ps.Pairwise (fun x y => 2≤gap (grid x) (grid y)) := by
  have a := HalfNet.whole p
  have n : 0<(k:Int) := by have := p.nontrivial;omega
  have l := Int.mul_pos p.side p.side
  have eq (x) (m : x∈ps) : (k:Int)*x.area=6*s^2 := by
    have z := a.areas x m
    unfold Junction.weight at z;norm_cast at z
  apply List.Pairwise.imp_of_mem _ p.separate
  intro x y u v t
  have i := eq x u;have j := eq y v
  have g : 0<x.area := by
    by_cases b : 0<x.area
    · exact b
    have := Int.mul_nonneg (show 0≤(k:Int) by omega) (show 0≤ -x.area by omega)
    grind
  exact gridGap (p.valid _ u) (p.valid _ v) g
    (Int.eq_of_mul_eq_mul_left (Int.ne_of_gt n) (i.trans j.symm)) t

/-- Length counted via tile boundaries, taking half of the excess over
the outer perimeter. -/
def seam (s : Int) (ps : List Box) := (perimeter ps-6*s)/2

theorem seamBound (p : Dissection s k ps) :
    (k:Rat)*(k-1:Rat)≤energy ps ∧
    energy ps=(matrices ps).det-3*k*(s:Rat)^2 ∧
    9*k*(s:Rat)^2+3*k*(k-1:Rat)≤(seam s ps+3*s)^2 := by
  have l := lower _ (separated p)
  have i := energyIdentity ps
  rw [p.count] at l i
  rw [board p] at i
  have u := squareBound (matrices ps)
  rw [←perEq] at u
  unfold seam;grind
#print axioms seamBound
end Shape24
