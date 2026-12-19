import Plus.Ring65Shell
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

/-- Replace loose support bounds by their extremal values. -/
def tight (p : Box) : Box :=
  ⟨max p.a (p.e-p.d),min p.b (p.f-p.c),max p.c (p.e-p.b),min p.d (p.f-p.a),
    max p.e (p.a+p.c),min p.f (p.b+p.d)⟩
theorem exactTight (p : Box) (t : Cell) : (tight p).has t ↔ p.has t := by
  have := t.low;have := t.high
  simp only [Box.has,tight];omega

theorem tightValid (t : Cell) (u : p.has t) : (tight p).ok := by
  have a := (exactTight _ _).mpr u
  unfold Box.ok
  have := t.low;have := t.high
  simp only [tight,Box.has] at u a ⊢
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

theorem tightSub (u : Under p q) : Under (tight p) q := by
  simp only [Under,tight] at *;omega

def Valid (s : Int) (k : Nat) (q : Box) := q.ok ∧ Price s k q
theorem Valid.back (u : Valid s k p) : Valid s k (unturn p) := by
  obtain ⟨z,i,l,r,h⟩ := u
  refine ⟨by simp only [unturn,Box.ok] at *;omega,i,l,r,?_⟩
  unfold Junction.weight
  rw [←areaTurn,cancel'];exact h
#print axioms tightValid

end Ring65
