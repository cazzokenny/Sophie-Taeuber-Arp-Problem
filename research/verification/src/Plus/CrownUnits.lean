import Plus.CrownPass
namespace Count15
open Narrow Patch15 Strip
set_option maxHeartbeats 2700000
set_option linter.unusedSectionVars false
variable {p : Nat} {k R W L x y w m A r i j z a b s t : Int} {ps qs ts : List Key}
variable {q : Nat} {D C u v : Int}

theorem euclid (n m : Nat) : ∃ a b : Int, (n.gcd m:Int)=a*n+b*m := by
  by_cases l : n=0
  · exact ⟨0,1,by simp [l]⟩
  obtain ⟨a,b,e⟩ := euclid (m%n) n
  rw [Nat.gcd_rec,e,Int.natCast_emod]
  refine ⟨b-a*((m:Int)/n),a,?_⟩
  have := Int.emod_add_mul_ediv m n
  grind
termination_by n
decreasing_by exact Nat.mod_lt _ (by omega)

def Same (q : Nat) (a b : Int) := a%(q:Int)=b%q

theorem Same.iff : Same q a b ↔ (q:Int)∣a-b := by
  unfold Same;rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.dvd_iff_emod_eq_zero]

theorem reduce (h : Poly.IsPrime q) (l : 0<v) (c : ¬(q:Int)∣v) (u : Int) :
    ∃z : Int, 0≤z ∧ z<q ∧ Same q u (z*v) := by
  have a := Junction.cop h (n:=v.natAbs) (fun e => c (Int.natAbs_dvd_natAbs.mp e))
  obtain ⟨i,j,t⟩ := euclid q v.natAbs
  rw [a.gcd_eq_one,Int.natAbs_of_nonneg (by omega : 0≤v),Int.natCast_one] at t
  have p : (0:Int)<q := by have := h.1;omega
  refine ⟨(u*j)%q,Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ p,Same.iff.mpr ?_⟩
  refine ⟨u*i+(u*j/(q:Int))*v,?_⟩
  have t1 := Int.emod_add_mul_ediv (u*j) q
  grind

def Equation (y : Bool) (D C i j u v : Int) :=
  if y then Yeq D C i j u v else Beq D C i j u v

theorem lowerDen {y : Bool} (h : Poly.IsPrime q) (c : ¬(q:Int)∣D)
    (v0 : (q:Int)∣v) (e : Equation y D C i j u v) : (q:Int)∣u := by
  by_cases w : (q:Int)∣u
  · exact w
  have z : ¬(q:Int)∣v-u := fun e => w (by
    have := Int.dvd_sub v0 e
    rwa [show v-(v-u)=u by omega] at this)
  cases y
  · change D*u*(v-u)=C*v*(i*v-(i+j)*u) at e
    exact False.elim (prod h (prod h c w) z (by
      rw [e]
      exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right v0)))
  change D*u^2*(v-u)=C*v^2*(j*v-(i+j)*u) at e
  exact False.elim (prod h (prod h c (Zig.noSq h w)) z (by
    rw [e,show v^2=v*v by grind]
    exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right (Int.dvd_mul_of_dvd_left v0))))

theorem primitivePair {y : Bool} {u v : Int} (h : Poly.IsPrime q) (c : ¬(q:Int)∣D)
    (l : 0<u) (r : u<v) (e : Equation y D C i j u v) :
    ∃ a b : Int, 0<a ∧ a<b ∧ ¬(q:Int)∣b ∧ Equation y D C i j a b := by
  by_cases z : (q:Int)∣v
  · obtain ⟨a,rfl⟩ := lowerDen h c z e
    obtain ⟨b,rfl⟩ := z
    have m := h.1
    have t := Int.lt_of_mul_lt_mul_left (a:=q) (b:=0) (c:=a) (by simpa using l) (by omega)
    have w := Int.lt_of_mul_lt_mul_left r (by omega)
    have u : Equation y D C i j a b := by
      cases y
      · change Beq D C i j ((q:Int)*a) (q*b) at e
        change Beq D C i j a b
        unfold Beq at *
        apply Int.eq_of_mul_eq_mul_left (show (q:Int)^2≠0 by exact Int.ne_of_gt (Int.pow_pos (by omega)))
        grind
      change Yeq D C i j ((q:Int)*a) (q*b) at e
      change Yeq D C i j a b
      unfold Yeq at *
      apply Int.eq_of_mul_eq_mul_left (show (q:Int)^3≠0 by exact Int.ne_of_gt (Int.pow_pos (by omega)))
      grind
    exact primitivePair h c t w u
  exact ⟨u,v,l,r,z,e⟩
termination_by v.toNat
decreasing_by
  have := Int.mul_lt_mul_of_pos_right (show 1<(q:Int) by omega) (show 0<b by omega)
  omega
end Count15
