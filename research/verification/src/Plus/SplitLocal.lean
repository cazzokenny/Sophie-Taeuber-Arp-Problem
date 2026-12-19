import Plus.SplitRecover
open Contact Rect
namespace Split20
set_option maxHeartbeats 2500000
variable {x y z a b c S t w h : Rat} {xs ys : List Box} {n m : Nat}
open Two20
variable {p q k : Nat}


theorem Column.product (v : Column a b n x y xs) : x*y=(n:Rat)*a+b := by
  induction v with
  | cap _ _ _ _ f => rw [show ((1:Nat):Rat)=1 by decide];grind
  | cut _ _ _ _ ih => rw [Rat.natCast_add,show ((1:Nat):Rat)=1 by decide];grind

theorem legInverse (a1 : x*y=a) (p : 0<a) : y⁻¹=x*a⁻¹ := by
  apply inverseProd
  rw [show y*(x*a⁻¹)=a*a⁻¹ by rw [←Rat.mul_assoc,Rat.mul_comm y x,a1],
    Rat.mul_inv_cancel _ (by grind)]

theorem legRatio (a1 : x*y=a) (p : 0<x) : y=a*x⁻¹ := by
  rw [←a1,Rat.mul_comm x y,Rat.mul_assoc,Rat.mul_inv_cancel _ (by grind),Rat.mul_one]

theorem incompatible (h : 1<q) (v : 0<x) (t : tiny q x) (w : O q x⁻¹) : False := by
  have r : tiny q 1 := (t.mul w).change (Rat.mul_inv_cancel _ (by grind))
  have a : q∣1 := tiny.divides (by simpa using r)
  exact Nat.not_dvd_of_pos_of_lt (by decide) h a

theorem invTwo (k : Nat) (s : k%2=1) : O 2 (k:Rat)⁻¹ := by
  by_cases h : O 2 (k:Rat)⁻¹
  · exact h
  have t : Poly.IsPrime 2 := ⟨by decide,fun _ _ _ => by omega⟩
  have a := Fork.inv t h
  rw [Rat.inv_inv] at a
  have u : tiny 2 (k:Rat) := ⟨_,a,by rw [Rat.mul_comm,Rat.div_mul_cancel (by decide : ((2:Nat):Rat)≠0)]⟩
  have := Nat.dvd_iff_mod_eq_zero.mp u.divides
  omega

theorem divTwo (k : Nat) (s : k%2=0) : tiny 2 (k:Rat) := by
  obtain ⟨d,h⟩ := Nat.dvd_iff_mod_eq_zero.mpr s
  exact ⟨_,O.natural 2 d,by rw [h,Rat.natCast_mul]⟩

theorem costParity (o : p%2=1) (n : Nat) :
    (n%2=0 → tiny 2 ((n:Rat)*amount p+2)) ∧
    (n%2=1 → O 2 ((n:Rat)*amount p+2)⁻¹) := by
  have a : (n:Rat)*amount p+2=↑(n*(3*p)+2:Nat) := by
    simp only [amount,Rat.natCast_add,Rat.natCast_mul,show ((3:Nat):Rat)=3 by decide,
      show ((2:Nat):Rat)=2 by decide]
  rw [a]
  have z : (n*(3*p)+2)%2=n%2 := by
    rw [Nat.add_mod,Nat.mul_mod n,show 3*p%2=1 by omega]
    omega
  exact ⟨fun v => divTwo _ (z.trans v),fun v => invTwo _ (z.trans v)⟩

theorem amountAtTwo (o : p%2=1) : O 2 (amount p) ∧ O 2 (amount p)⁻¹ := by
  rw [show amount p=↑(3*p:Nat) by simp [amount,Rat.natCast_mul]]
  exact ⟨O.natural _ _,invTwo _ (by omega)⟩

def colour (n : Nat) (x : Rat) := if n%2=0 then tiny 2 x else O 2 x⁻¹

theorem initialColour (o : p%2=1) (h : 0<amount p) (u : 0<side p) (n : Nat) :
    colour n (width p n) := by
  have f := costParity o n
  have k := weightEq p n
  have z : side p=↑(p+2:Nat) := by simp [side,Rat.natCast_add]
  unfold colour
  split
  next j =>
    rw [Rat.mul_comm] at k
    rw [legRatio k u]
    exact (f.1 j).mul (by rw [z];exact invTwo _ (by omega))
  next j =>
    have nn := Rat.mul_nonneg (show 0≤(n:Rat) from Rat.natCast_nonneg) (show 0≤amount p by grind)
    rw [Rat.mul_comm] at k
    rw [legInverse k (by grind)]
    exact (show O 2 (side p) by rw [z];exact O.natural _ _).mul (f.2 (by omega))
end Split20
