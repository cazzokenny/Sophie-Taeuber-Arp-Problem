import Plus.Factors
open Poly Poly.Lengths Peel
namespace Exact
set_option maxHeartbeats 2200000

theorem transported {U : Nat → Rat} {R : Rat} {n : Nat} (w : Progress U R 0 n) (p : 0<R)
    {q : Fr} {v : Rat} (h : Reads q v)
    (j k : Nat) (l : 2≤j) (cap : j+2*k≤n) :
    ((up q j k).1:Rat)*U j=((up q j k).2:Rat)*(U (j+2*k)*v) := by
  induction k with
  | zero =>
    rw [up,←h.eq];simp;grind
  | succ k ih =>
    have t := ih (by omega)
    have a := w.straight p (j:=j+2*k) (by omega) (by omega)
    rw [show j+2*(k+1)=j+2*k+2 by omega,up]
    simp only [Lengths.mul,Rat.natCast_mul,cast1]
    calc
      _ = (((up q j k).1:Rat)*U j)*((j+2*k:Nat)+1:Rat) := by grind
      _ = ((up q j k).2:Rat)*(U (j+2*k)*((j+2*k:Nat)+1:Rat))*v := by rw [t];grind
      _ = _ := by rw [a];grind

theorem avoidFinite {U : Nat → Rat} {R : Rat} {m : Nat}
    (w : Progress U R 0 (m+1)) (p : 0<R) (hm : 260≤m)
    {x : Rat} {j i : Nat} (l : 2≤j) (cap : j≤i) (par : i%2=j%2)
    {a : Nat} (ha : a ∈ seed) (hi : i=24 ∨ i=25)
    (low : ((m:Rat)-1)*U j < m*x) (high : m*x<((m:Rat)+1)*U j) :
    U i*val (factor i a) ≠ x := by
  intro e
  let k := (i-j)/2
  let q := factor i a
  have b : j+2*k=i := by unfold k;omega
  have h : k ∈ List.range 12 := List.mem_range.mpr (by unfold k;omega)
  have gap : away (Lengths.up q j k) := by
    rcases hi with rfl|rfl
    · have m0 : q ∈ widths := List.mem_map_of_mem (f:=fun n => (n,16128)) ha
      have g := lastComparisons.1 q m0 k h
      rwa [show 24-2*k=j by omega] at g
    · have m0 : q ∈ heights := List.mem_map_of_mem (f:=fun n => (672,n)) ha
      have g := lastComparisons.2 q m0 k h
      rwa [show 25-2*k=j by omega] at g
  have d := dimFact (i:=i) ha
  have f := transported w p d.1 j k l (by omega)
  rw [b,e] at f
  let u := Lengths.up q j k
  have hd : 0<(u.2:Rat) := Rat.natCast_pos.mpr (denominator q d.2.2.1.1 j k l)
  have hp := w.pos j (by omega) (by omega)
  change (u.1:Rat)*U j=u.2*x at f
  have t := congrArg (fun z : Rat => z*m) f;dsimp only at t
  have g : m*u.1>(m+1)*u.2 ∨ m*u.1<(m-1)*u.2 := tail m hm gap
  have eq : ((m-1:Nat):Rat)=(m:Rat)-1 := by
    have y := cast1 (m-1);rw [show m-1+1=m by omega] at y;grind
  rcases g with a|a
  · have z := Rat.natCast_lt_natCast.mpr a
    rw [Rat.natCast_mul,Rat.natCast_mul,cast1] at z
    have := Rat.mul_lt_mul_of_pos_right z hp
    have := Rat.mul_lt_mul_of_pos_right high hd
    grind
  · have z := Rat.natCast_lt_natCast.mpr a
    rw [Rat.natCast_mul,Rat.natCast_mul,eq] at z
    have := Rat.mul_lt_mul_of_pos_right z hp
    have := Rat.mul_lt_mul_of_pos_right low hd
    grind
#print axioms avoidFinite
end Exact
