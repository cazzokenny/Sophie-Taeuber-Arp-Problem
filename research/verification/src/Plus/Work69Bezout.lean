import Plus.FiveMod
namespace Branch69
set_option maxHeartbeats 4000000
theorem combine {x y z : Rat} (a : x=0) (b : y=0) (k l r : Rat)
    (hk : k≠0) (e : k*z=l*x+r*y) : z=0 := by
  rw [a,b] at e
  exact (Rat.mul_eq_zero.mp (show k*z=0 by grind)).resolve_left hk

theorem nz {x y : Rat} (a : x≠0) (b : y≠0) : x*y≠0 :=
  fun e => (Rat.mul_eq_zero.mp e).elim a b

theorem stop {x y : Rat} (a : x=0) (b : y≠0) (k : Rat)
    (hk : k≠0) (e : x=k*y) : False := nz hk b (e.symm.trans a)

theorem sharp {x y : Rat} (h : 0<x) (f : 0≤y) : 0<x+y := by grind

theorem addP {x y : Rat} (h : 0<x) (f : 0<y) : 0<x+y := by grind

end Branch69
