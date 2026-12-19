import Plus.StepVizTransport
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

open Poly Poly.Lengths Peel Exact
namespace Marked
set_option maxHeartbeats 3200000
variable {p m r : Nat}

theorem follow {A S x y : Rat} {q : Fr} (a : Law p 0 A 0 S) (k : Nat)
    (h : Rest A 0 S (24+k) q x y) :
    ∃ us u v, Names (peel p 0 24 k q).1 us ∧
      Rest A 0 S 24 (peel p 0 24 k q).2 u v ∧
      Tracked (u,v) A x y 0 ((us++entries u false).map (bar A)) := by
  induction k generalizing q x y with
  | zero =>
    have z := h.mass
    have w : x*y=24*A := by grind
    exact ⟨[],x,y,.nil,h,seedBlock h.cx h.cy w⟩
  | succ k ih =>
    have e := h.mass
    rw [←Nat.add_assoc,cast1] at e
    obtain ⟨z,cz,_,cut,b⟩ := a.dropStep (24+k) (by omega) h.cx h.smallX e
    have sy := h.smallY
    have nr := a.read h.rx (24+k) cz b
    obtain ⟨us,u,v,t,w,f⟩ := ih (q:=Exact.next p 0 (24+k) q) (x:=z) (y:=x)
      ⟨nr,cz,h.cx,by grind,by grind,h.smallX⟩
    rw [peel]
    exact ⟨x::us,u,v,Names.cons h.rx t,w,strip h.cx cz a.pc cut a.pa f⟩

theorem taggedArm (d : Data p m r) (l : 24≤m) (hp : IsPrime p) :
    ∃ a,Names (arm p m true) a ∧
      Tracked (d.X true 24,d.X true 25) d.A 1 d.W 0 (a.map (bar d.A)) := by
  have c := d.pc
  have w := d.wp
  have x := d.xLaw true
  have t : 24+(m-24)=m := Nat.add_sub_of_le l
  have v : Rest d.A 0 d.S (24+(m-24)) (1,1) 1 d.W := by
    rw [t]
    have z := d.weight
    exact ⟨⟨by grind,by change (0:Rat)<(↑(1:Nat):Rat);grind,by simp⟩,by grind,w,by simp;grind,
      by unfold Data.S;grind,by unfold Data.W Data.S;grind⟩
  obtain ⟨us,u,b,n,g,h⟩ := follow d.emptyLaw (m-24) v
  have f := matchPeel d.emptyLaw x.pos (by
    intro j a b;have := x.product j a b;grind) 24 (by decide) (m-24)
      (q:=(1,1)) (by omega) (by rw [t];exact d.xStart true)
  have a := g.rx.equal f.2 rfl
  subst u
  have e := (insertU d l hp).1
  have z : b=d.X true 25 := by
    have j := g.mass
    have z := x.pos 24 (by decide) (by omega)
    apply fieldCancel (by grind : d.X true 24≠0)
    simp only [Rat.natCast_ofNat] at j;grind
  subst b
  refine ⟨us++entries (d.X true 24) false,?_,h⟩
  obtain ⟨q,k⟩ := regular hp
  unfold arm;simp only [beq_iff_eq,q,k,Bool.and_eq_true,false_and,if_false,if_true]
  exact n.join (seedNames g.rx false false)
end Marked
end Frame09
