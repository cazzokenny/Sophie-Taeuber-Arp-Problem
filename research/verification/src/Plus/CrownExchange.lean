import Plus.CrownSwitch
open Std Lean.Grind
namespace Exchange37
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
/-- Input at the H = S ∪ T quotient of Study 36. Coordinates on the
    three-dimensional quotient are arbitrary. Cycles need only span.
    The two rows are independent boundary pairings on H. -/
structure QuotientData (s : Nat) (I : Type) where
  cycle : I → Vec
  generate : spans cycle
  f : Vec
  g : Vec
  rank : independent f g
  q : Gram
  b : Vec
  first : ∀i, Measured s (f.dot (cycle i))
  second : ∀i, Measured s (g.dot (cycle i))
  gram : ∀i j, Measured s (q.bl (cycle i) (cycle j))
  live : ∀i, Actual s (b.dot (cycle i))

variable {s : Nat} {I : Type}

def QuotientData.chooseThree (d : QuotientData s I) (i j k : I) : Data s where
  f := read3 (d.cycle i) (d.cycle j) (d.cycle k) d.f
  g := read3 (d.cycle i) (d.cycle j) (d.cycle k) d.g
  q := d.q.restrict (d.cycle i) (d.cycle j) (d.cycle k)
  b := read3 (d.cycle i) (d.cycle j) (d.cycle k) d.b
  first := ⟨d.first i,d.first j,d.first k⟩
  second := ⟨d.second i,d.second j,d.second k⟩
  row1 := ⟨d.gram i i,d.gram i j,d.gram i k⟩
  row2 := ⟨d.gram j i,d.gram j j,d.gram j k⟩
  row3 := ⟨d.gram k i,d.gram k j,d.gram k k⟩
  live := ⟨d.live i,d.live j,d.live k⟩

theorem QuotientData.exchange (d : QuotientData s I) (x : Vec)
    (u : d.f.dot x=0) (v : d.g.dot x=0) (w : d.b.dot x≠0) :
    Scaled s (d.q.value x) (d.b.dot x) := by
  obtain ⟨i,j,k,h⟩ := d.generate.select
  obtain ⟨t,e⟩ := cramer _ _ _ x h
  rw [←e] at u v w ⊢
  rw [←read_mix] at u v w
  rw [←Gram.readValue,←read_mix]
  have a : ¬null t := by
    intro p;apply w
    simp only [Vec.dot,p.1,p.2.1,p.2.2];grind
  exact (d.chooseThree i j k).scale t (change_rows h d.rank) a u v

/-- The actual integer witness and the same nonzero rational multiplier
    for the two bounds. No division by the quadratic value is used. -/
theorem QuotientData.integerWitness (d : QuotientData s I) (x : Vec)
    (u : d.f.dot x=0) (v : d.g.dot x=0) (w : d.b.dot x≠0) :
    ∃t : Rat,∃a : Int,t≠0 ∧ t^2*d.q.value x=(a:Rat) ∧
    -(10^8*(s:Rat)^5)≤(a:Rat) ∧ (a:Rat)≤10^8*(s:Rat)^5 ∧
    -(10^8*(s:Rat)^3)≤t*d.b.dot x ∧ t*d.b.dot x≤10^8*(s:Rat)^3 := by
  obtain ⟨t,n,⟨h,a,e⟩,b⟩ := d.exchange x u v w
  rw [e] at h
  exact ⟨t,a,n,e,h.1,h.2,b⟩
end Exchange37
