import Plus.LinkMixed
open Poly Contact Fork
namespace Link
set_option maxHeartbeats 1900000
variable {p q k : Nat} {u r w h t x y : Rat}

def Fee (p : Nat) (x : Rat) := ∃ a : Nat, p*x=6*(a:Rat)
theorem Fee.softAt (hp : IsPrime p) (hq : IsPrime q) (a : Fee p x) : soft q x := by
  obtain ⟨i,f⟩ := a
  exact fixed hq (Junction.primeFree hp) (2*i) (by
    rw [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat];grind)

theorem away (hp : IsPrime p) (hq : IsPrime q) (n : q≠p)
    {i : Nat} (a : (p:Rat)*x=i) : O q x := by
  have h := hp.1;have g := hq.1
  have c : ¬q∣p := by
    intro f
    have := Nat.le_of_dvd (by omega : 0<p) f
    exact hp.2 q g (by omega) (Nat.dvd_iff_mod_eq_zero.mp f)
  exact ⟨p,by omega,Junction.cop hq c,i,by rw [Rat.intCast_natCast];grind⟩

theorem Fee.localHalf (hp : IsPrime p) (hq : IsPrime q) (n : q≠p)
    (e : Fee p x) : O q (x/2) := by
  obtain ⟨i,f⟩ := e
  apply away hp hq n (i:=3*i)
  rw [Rat.natCast_mul,Rat.natCast_ofNat,Rat.div_def]
  have t := Rat.mul_inv_cancel 2 (show (2:Rat)≠0 by grind)
  grind

theorem Fee.evenPole (hp : IsPrime p) (hq : IsPrime q) (n : q≠p)
    (e : Fee p (u*x)) (b : ¬O q u) : O q (x/(2*q)) := by
  have z := (e.localHalf hp hq n).mul (inv hq b)
  apply z.change
  have h := Rat.natCast_pos.mpr (show 0<q by have := hq.1;omega)
  have i := Rat.mul_inv_cancel q (by grind)
  have j := Rat.mul_inv_cancel u (nz b)
  have k := Rat.mul_inv_cancel 2 (show (2:Rat)≠0 by grind)
  apply Peel.canc (show 0<2*(q:Rat) by grind)
  rw [Rat.div_def,Rat.div_def,Rat.div_def]
  have a := Rat.mul_inv_cancel (2*q) (by grind)
  grind

theorem onePole (hq : IsPrime q) (a : soft q (u*(u+t)))
    (b : soft q (u^2-r^2+w*t)) (l : ¬O q u) (d : O q r) : O q (u-w) := by
  have z := cut hq l a
  have e := (mild z.sq).sub (a.mul (twoO q))
  have f : soft q (t^2-u^2) := e.change (by grind)
  have x : ¬O q t := fun c => l ((z.sub c).change (by grind))
  have g : O q (t+w) := cut hq x (((f.add b).add (mild d.sq)).change (by grind))
  exact (z.sub g).change (by grind)

theorem bothOrNone (hq : IsPrime q) (a : soft q (u*(u+t)))
    (b : soft q (u^2-r^2+w*t)) (l : ¬O q u) (d : O q w) : ¬O q r :=
  fun z => l (((onePole hq a b l z).add d).change (by grind))
end Link
