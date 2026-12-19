import Plus.RectChargeBoth
open Contact Poly Peel
namespace Rect.Census
set_option maxHeartbeats 1000000
variable {a b c x y z s : Rat} {t H : Nat} {ts : List Box} {f : Nat → Nat}
def power (t : Nat) : Rat := ↑(2^t:Nat)
theorem ppos (t : Nat) : 0<power t := Rat.natCast_pos.mpr (Nat.pow_pos (by decide))
theorem pnz (t : Nat) : power t≠0 := by have := ppos t;grind
theorem nonzero (u : x≠0) (v : y≠0) : x*y≠0 := by
  intro e
  have b := congrArg (fun r : Rat => r*y⁻¹) e
  dsimp only at b
  rw [Rat.mul_assoc,Rat.mul_inv_cancel _ v] at b;grind
theorem high (u : t≤H) : small 2 (power H) (power t) := by
  have l := Nat.pow_dvd_pow 2 u
  obtain ⟨n,h⟩ := l
  have e : power H=↑n*power t := by unfold power;rw [h,Rat.natCast_mul,Rat.mul_comm]
  unfold small;rw [e,Rat.mul_assoc,Rat.mul_inv_cancel _ (pnz _),Rat.mul_one]
  exact O.natural _ _
theorem clear {q : Nat} (u : c≠0) (v : y≠0) (g : small q (c*x) (c*y)) : small q x y := by
  unfold small at g;rw [invert u v] at g
  apply g.change
  calc
    _ = x*y⁻¹*(c*c⁻¹) := by grind
    _ = _ := by rw [Rat.mul_inv_cancel _ u];grind
theorem misses (b0 : b≠0) (t0 : 0<t) : ¬small 2 b (b*power t) := by
  intro h
  have k := clear (x:=1) b0 (pnz t) (by rw [Rat.mul_one];exact h)
  have u : (2:Nat)^t∣1 := payPower twoPrime (by rw [show ((1:Nat):Rat)=1 by decide];exact k)
  have g := Nat.pow_le_pow_right (show 0<2 by decide) (show 1≤t by omega)
  have := Nat.le_of_dvd (by decide : 0<1) u;omega

structure Level (a b : Rat) (H : Nat) : Prop where
  left : a≠0
  right : b≠0
  fit : small 2 a (b*power H)
  rev : small 2 (b*power H) a

theorem Level.fits (h : Level a b H) (u : t≤H) : small 2 a (b*power t) :=
  h.fit.trans ((small.refl _ h.right).times (high u) h.right (pnz _)) (nonzero h.right (pnz _))

theorem upper (h : Level a b H) (g : rule 2 ts f a b ts.length) (u : t≤H) (v : 0<t) :
    let i := count 2 0 (b*power t) ts
    i<ts.length ∧ 2^t∣chain f i (ts.length-i) := by
  have m := misses h.right v
  have n := nonzero h.right (pnz t)
  have w := chargeHigh g n (h.fits u) m
  refine ⟨(g _ n (h.fits u) m).1,?_⟩
  rw [Rat.mul_comm] at w
  exact payPower twoPrime (clear h.right (pnz t) w)

theorem lower (h : Level a b H) (g : rule 2 ts f a b ts.length) (u : t≤H) (v : 0<t) :
    let i := count 2 0 (b*power t) ts
    2^(H+1) ∣ chain f 0 (i+1)*2^t := by
  let A := chain f 0 (count 2 0 (b*power t) ts+1)
  have k := chargeLow twoPrime g (nonzero h.right (pnz t)) h.left (h.fits u) (misses h.right v)
  have d := k.trans h.fit h.left
  have j : small 2 (↑A*power t*(2:Rat)⁻¹) (power H) := by
    apply clear h.right (pnz _)
    apply O.change d
    rw [Rat.natCast_ofNat];unfold A;grind
  have e := j.times (small.refl 2 (by decide : (2:Rat)≠0)) (pnz H) (by decide)
  have eq : power H*2=power (H+1) := by unfold power;rw [Nat.pow_succ,Rat.natCast_mul,Rat.natCast_ofNat]
  rw [eq,Rat.mul_assoc (↑A * power t),Rat.inv_mul_cancel _ (by decide),Rat.mul_one] at e
  apply payPower twoPrime
  rw [Rat.natCast_mul]
  exact e
#print axioms lower
end Rect.Census
