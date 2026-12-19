import Plus.StepVizSynchronized
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

open Poly Poly.Lengths Exact
variable {p m r : Nat}

def Contains (d : Data p m r) (x y : Rat) :=
  x*y=24*d.A ∧ Plan d.A x y 0 ((entries x false).map (bar d.A)) ∧
  ∃ us, Names (arm p m true) (us++entries x false) ∧
    ∀ ts, Plan d.A x y 0 ts → Plan d.A 1 d.W 0 (us.map (bar d.A)++ts)

theorem regular (hp : IsPrime p) : p≠77 ∧ p≠385 := by
  constructor
  · intro t;rw [t] at hp;exact hp.2 7 (by decide) (by decide) (by decide)
  intro t;rw [t] at hp;exact hp.2 5 (by decide) (by decide) (by decide)

theorem insertU (d : Data p m r) (l : 24≤m) (hp : IsPrime p) :
    Contains d (d.X true 24) (d.X true 25) := by
  have c := d.pc
  have w := d.wp
  have x := d.xLaw true
  have t : 24+(m-24)=m := Nat.add_sub_of_le l
  have v : Rest d.A 0 d.S (24+(m-24)) (1,1) 1 d.W := by
    rw [t]
    have z := d.weight
    exact ⟨⟨by grind,by change (0:Rat)<(↑(1:Nat):Rat);grind,by simp⟩,by grind,w,by simp;grind,
      by unfold Data.S;grind,by unfold Data.W Data.S;grind⟩
  obtain ⟨us,u,b,n,g,_,_,h⟩ := walk d.emptyLaw 24 (by decide) (m-24) v
  have f := matchPeel d.emptyLaw x.pos (by
    intro j a b;have := x.product j a b;grind) 24 (by decide) (m-24)
      (q:=(1,1)) (by omega) (by rw [t];exact d.xStart true)
  have a := g.rx.equal f.2 rfl
  subst u
  have e : d.X true 24*d.X true 25=24*d.A := by
    have q := x.product 24 (by decide) (by omega)
    simp only [Rat.natCast_ofNat] at q;grind
  have z : b=d.X true 25 := by
    have j := g.mass
    have u := x.pos 24 (by decide) (by omega)
    apply fieldCancel (by grind : d.X true 24≠0)
    simp only [Rat.natCast_ofNat] at j;grind
  subst b
  refine ⟨e,fill false false g.cx g.cy e,us,?_,h⟩
  obtain ⟨q,k⟩ := regular hp
  unfold arm
  simp only [beq_iff_eq,q,k,Bool.and_eq_true,false_and,if_false,if_true]
  exact n.join (seedNames g.rx false false)
end Frame09
