import Plus.LocalRing
import Plus.Step68Flux
open Poly Contact Cut68
namespace Layer68
set_option maxHeartbeats 1400000
def small (q : Nat) (x : Rat) := ∃ v : Rat, O q v ∧ x=q*v
variable {x y z : Rat} {q : Nat}

theorem zero (q : Nat) : small q 0 := ⟨0,O.zero q,by grind⟩
theorem small.neg (h : small q x) : small q (-x) := by
  obtain ⟨u,g,rfl⟩ := h;exact ⟨-u,g.neg,by grind⟩
theorem small.add (h : small q x) (k : small q y) : small q (x+y) := by
  obtain ⟨u,g,rfl⟩ := h;obtain ⟨v,f,rfl⟩ := k
  exact ⟨u+v,g.add f,by grind⟩
theorem small.sub (h : small q x) (k : small q y) : small q (x-y) := by
  rw [show x-y=x+ -y by grind];exact h.add k.neg
theorem small.mul (h : small q x) (k : O q y) : small q (x*y) := by
  obtain ⟨u,g,rfl⟩ := h;exact ⟨u*y,g.mul k,by grind⟩
theorem small.reg (h : small q x) : O q x := by
  obtain ⟨u,g,rfl⟩ := h;exact (O.natural q q).mul g
theorem small.change (h : small q x) (e : x=y) : small q y := e ▸ h

theorem small.integer {i : Int} (h : small q i) : (q:Int)∣i := by
  obtain ⟨v,⟨d,_,g,b,e⟩,t⟩ := h
  have u : (q:Int)∣i*d := by
    refine ⟨b,?_⟩;apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul,Rat.intCast_natCast,t,←e];grind
  have w := Int.natAbs_dvd_natAbs.mpr u
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at w
  exact Int.natAbs_dvd_natAbs.mp (by
    rw [Int.natAbs_natCast];exact g.dvd_of_dvd_mul_right w)

theorem largeTimes (hp : IsPrime q) (bad : ¬O q x) (p : O q (x*y)) : small q y := by
  have u : q∣x.den := by
    by_cases z : q∣x.den
    · exact z
    exact False.elim (bad ⟨x.den,x.den_pos,Junction.cop hp z,_,O.reduced x⟩)
  have g : q.Coprime x.num.natAbs := by
    apply Junction.cop hp
    intro e;have d := Nat.dvd_gcd e u
    rw [x.reduced] at d;have := Nat.le_of_dvd (show 0<1 by decide) d
    have := hp.1;omega
  obtain ⟨b,l,r,a,t⟩ := p
  obtain ⟨d,eq⟩ := u
  have f : y*x.num*b=a*(q:Rat)*d := by
    rw [←O.reduced,←t,eq,Rat.natCast_mul];grind
  have z : 0<x.num.natAbs := by
    by_cases w : x.num.natAbs=0
    · rw [w,Nat.coprime_iff_gcd_eq_one,Nat.gcd_zero_right] at g;have := hp.1;omega
    omega
  have qp : 0<(q:Rat) := Rat.natCast_pos.mpr (by have := hp.1;omega)
  have c : y/q*q=y := Rat.div_mul_cancel (by grind)
  have e : y/q*x.num*b=a*d := by
    have h : y/q*x.num*b*q=a*d*q := by
      rw [show y/q*x.num*b*q=y/q*q*x.num*b by grind,c,f];grind
    have := Rat.mul_lt_mul_right (a:=y/q*x.num*b) (b:=a*d) qp
    have := Rat.mul_lt_mul_right (a:=a*d) (b:=y/q*x.num*b) qp
    grind
  refine ⟨y/q,⟨x.num.natAbs*b,Nat.mul_pos z l,g.mul_right r,?_⟩,by grind⟩
  by_cases v : 0≤x.num
  · refine ⟨a*d,?_⟩
    rw [Rat.intCast_mul,Rat.natCast_mul,←Rat.intCast_natCast (n:=x.num.natAbs),Int.natAbs_of_nonneg v,
      Rat.intCast_natCast];grind
  refine ⟨-(a*d),?_⟩
  rw [Rat.intCast_neg,Rat.intCast_mul,Rat.natCast_mul,←Rat.intCast_natCast (n:=x.num.natAbs),
    show (x.num.natAbs:Int) = -x.num by omega,Rat.intCast_neg,Rat.intCast_natCast];grind

theorem sumSmall {E : Type} {l : List E} {f : E → Rat} (h : ∀ e∈l, small q (f e)) :
    small q (tot l f) := by
  induction l with
  | nil => exact zero q
  | cons j l ih =>
    rw [List.forall_mem_cons] at h;rw [add]
    exact h.1.add (ih h.2)

def residue (q : Nat) : Setoid Rat where
  r x y := small q (x-y)
  iseqv := ⟨fun x => (zero q).change (by grind),fun h => h.neg.change (by grind),
    fun u v => (u.add v).change (by grind)⟩
theorem someRep {q : Nat} (u : Quotient (residue q)) : ∃ x, Quotient.mk (residue q) x=u := by
  induction u using Quotient.ind with
  | _ x => exact ⟨x,rfl⟩
noncomputable def liftRep {q : Nat} (u : Quotient (residue q)) := Classical.choose (someRep u)
noncomputable def rep (q : Nat) (x : Rat) : Rat := liftRep (Quotient.mk (residue q) x)

theorem close (q : Nat) (x : Rat) : small q (rep q x-x) :=
  @Quotient.exact Rat (residue q) _ _ (Classical.choose_spec (someRep (Quotient.mk (residue q) x)))
theorem collapse (e : small q (x-y)) : rep q x=rep q y := by
  unfold rep;rw [show Quotient.mk (residue q) x=Quotient.mk (residue q) y from
    @Quotient.sound Rat (residue q) x y e]
end Layer68
