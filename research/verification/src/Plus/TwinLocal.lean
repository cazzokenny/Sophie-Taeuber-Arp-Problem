import Plus.TridentGrid
import Plus.SeamSum
open Poly Poly.Edge Contact Fork
namespace Two20
set_option maxHeartbeats 3400000
set_option linter.unusedSectionVars false
variable {p : Nat} {x y z a b c d : Rat}

structure Large (p : Nat) : Prop where
  prime : IsPrime p
  lower : 7≤p

theorem Large.pos (l : Large p) : 0<(p:Rat) := Rat.natCast_pos.mpr (by have := l.lower;omega)
theorem Large.ne (l : Large p) : (p:Rat)≠0 := by have := l.pos;grind
theorem Large.big (l : Large p) : 6<(p:Rat) := by
  have t := Rat.natCast_lt_natCast.mpr (show 6<p by have := l.lower;omega)
  simpa using t

/-- Membership in p times the local ring. -/
def tiny (p : Nat) (x : Rat) := ∃ v, O p v ∧ x=(p:Rat)*v

theorem tiny.of (o : O p x) : tiny p (p*x) := ⟨_,o,rfl⟩
theorem tiny.zero (p : Nat) : tiny p 0 := ⟨_,O.zero p,by grind⟩
theorem tiny.change (t : tiny p x) (e : x=y) : tiny p y := e ▸ t
theorem tiny.reg (t : tiny p x) : O p x := by
  obtain ⟨v,h,e⟩ := t;exact ((integer p p).mul h).change e.symm
theorem tiny.add (t : tiny p x) (u : tiny p y) : tiny p (x+y) := by
  obtain ⟨v,h,e⟩ := t;obtain ⟨w,k,f⟩ := u
  exact ⟨_,h.add k,by grind⟩
theorem tiny.sub (t : tiny p x) (u : tiny p y) : tiny p (x-y) := by
  obtain ⟨v,h,e⟩ := t;obtain ⟨w,k,f⟩ := u
  exact ⟨_,h.sub k,by grind⟩
theorem tiny.neg (t : tiny p x) : tiny p (-x) := ((tiny.zero _).sub t).change (by grind)
theorem tiny.mul (t : tiny p x) (u : O p y) : tiny p (x*y) := by
  obtain ⟨v,h,e⟩ := t;exact ⟨_,h.mul u,by grind⟩
theorem tiny.scale (t : tiny p x) (u : O p y) : tiny p (y*x) := (t.mul u).change (by grind)
theorem tiny.divides {k : Nat} (t : tiny p (k:Rat)) : p∣k := by
  obtain ⟨v,h,e⟩ := t
  simpa using O.divides h e.symm (show p^1∣p by simp)
theorem tiny.mod (t : tiny p (x-y)) (w : O p y) : O p x :=
  (t.reg.add w).change (by grind)
theorem tiny.product (t : tiny p (x-a)) (u : tiny p (y-b)) (r : O p a) (s : O p b) :
    tiny p (x*y-a*b) := ((t.mul (u.mod s)).add (u.scale r)).change (by grind)

theorem Large.smallInv (l : Large p) (b : ¬O p x) : tiny p x⁻¹ := by
  refine ⟨_,Fork.inv l.prime b,?_⟩
  rw [Rat.mul_comm,Rat.div_mul_cancel l.ne]

theorem Large.integralInv (l : Large p) (b : ¬tiny p x) : O p x⁻¹ := by
  by_cases t : O p x⁻¹
  · exact t
  exact False.elim (b ((l.smallInv t).change (by rw [Rat.inv_inv])))

theorem Large.one (l : Large p) : ¬tiny p 1 := by
  intro k
  have t : p∣1 := tiny.divides (by simpa using k)
  exact Junction.nondiv (by decide) (by have := l.lower;omega) t
theorem Large.two (l : Large p) : ¬tiny p 2 := by
  intro k
  have t : p∣2 := tiny.divides (by simpa using k)
  exact Junction.nondiv (by decide) (by have := l.lower;omega) t
theorem Large.three (l : Large p) : ¬tiny p 3 := by
  intro k
  have t : p∣3 := tiny.divides (by simpa using k)
  exact Junction.nondiv (by decide) (by have := l.lower;omega) t

theorem cancelPole (l : Large p) (t : ¬O p x) (k : O p (p*(x*y))) : O p y := by
  have h := Rat.mul_inv_cancel x (Fork.nz t)
  obtain ⟨v,a,b⟩ := l.smallInv t
  apply (k.mul a).change
  rw [b] at h
  calc
    _ = (x*(p*v))*y := by grind
    _ = _ := by rw [h];grind

theorem higher (l : Large p) (t : ¬O p x) (s : ¬O p y) : ¬O p (p*(x*y)) :=
  fun f => s (cancelPole l t f)

theorem inverseProd {a b : Rat} (e : a*b=1) : a⁻¹=b := by
  have u : a≠0 := by intro z;rw [z] at e;grind
  have h := Rat.inv_mul_cancel a u
  calc
    _ = a⁻¹*(a*b) := by rw [e];grind
    _ = _ := by rw [←Rat.mul_assoc,h];grind

theorem cross (l : Large p) (n : ¬tiny p (x*y⁻¹)) (v : y≠0) : O p (y*x⁻¹) := by
  have z : x≠0 := by
    intro q;apply n;rw [q];exact (tiny.zero _).change (by grind)
  apply (l.integralInv n).change
  apply inverseProd
  rw [show x*y⁻¹*(y*x⁻¹)=(x*x⁻¹)*(y*y⁻¹) by grind,
    Rat.mul_inv_cancel _ z,Rat.mul_inv_cancel _ v];grind
end Two20
