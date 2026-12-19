import Plus.CrownPaths
open Std Lean.Grind
open Exchange37
namespace Boundary36
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
variable {V R : Type} {a : Table V R}
structure Leg where
  along : Bool
  length : Rat
  positive : 0<length

def Leg.inward (e : Leg) : Rat := if e.along then 0 else e.length

open Poly.Spectrum
theorem distance (l : List Leg) :
    0≤total Leg.inward l ∧ total Leg.inward l≤total Leg.length l := by
  induction l with
  | nil => rw [total,total];grind
  | cons e l ih =>
    rw [total,total,Leg.inward]
    have p := e.positive;split <;> grind

/-- The path issuing from an outer contact at fraction z, oriented
    inward. Coordinate 1 is the first side normal. The omitted coordinate
    increases along each retained run. u,v are internal translations. -/
structure Travel (a : Table V R) (z : Rat) (i j : Int) where
  start : Rat
  position : start=z ∨ start= -z ∨ start=z-1 ∨ start=1-z
  first : Leg
  transverse : first.along=false
  rest : List Leg
  limit : start+total Leg.length (first::rest)≤1
  path : V
  u : V
  v : V
  nx : Rat
  ny : Rat
  jump : Rat
  xbalance : a.k u path=((i-j:Int):Rat)+nx*jump
  ybalance : a.k v path=ny*jump
  parallel : ny=0 → nx=0 ∨ total Leg.inward (first::rest)=0 ∨
    total Leg.inward (first::rest)=2

theorem Travel.equal {z i j} (t : Travel a z i j) (f : a.flat) (x : 0<z) (y : z<1) :
    i=j := by
  have s : -1<t.start := by have := t.position;grind
  have p := t.first.positive
  have w : 0<total Leg.inward (t.first::t.rest) := by
    rw [total,Leg.inward,t.transverse]
    have := (distance t.rest).1
    simp only [Bool.false_eq_true,↓reduceIte];grind
  have m := (distance (t.first::t.rest)).2
  have n := t.limit
  have u := t.xbalance
  have v := t.ybalance
  rw [f,Rat.intCast_sub] at u
  rw [f] at v
  apply Rat.intCast_inj.mp
  rcases Rat.mul_eq_zero.mp v.symm with h|h
  · have := t.parallel h;grind
  rw [h] at u;grind

/-- A side subdivided at all internal contacts. Prefixes of length
    zero at the two outer corners may be trimmed. Interior zero
    intervals are retained. The last index is its weighted length. -/
inductive Bank (a : Table V R) : Rat → Int → Rat → Prop
  | last {z i} : Bank a z i ((1-z)*i)
  | split {z t i j u} : z≤t → 0<t → t<1 → Travel a t i j →
      Bank a t j u → Bank a z i ((t-z)*i+u)

theorem Bank.constant {z i r} (h : Bank a z i r) (f : a.flat) :
    r=(1-z)*i := by
  induction h with
  | last => rfl
  | split _ p q t _ ih =>
    rw [t.equal f p q,ih];grind

def Around (a : Table V R) :=
  ∃l : List Rat,l.length=6 ∧ (∀r∈l,∃i,Bank a 0 i r) ∧
    total (fun r => r) l=a.r a.actual+a.fixed

theorem Around.whole (m : Around a) (f : a.flat) : Lattice (a.r a.actual+a.fixed) := by
  obtain ⟨l,sz,w,e⟩ := m
  rw [←e]
  clear sz e
  induction l with
  | nil => exact ⟨0,rfl⟩
  | cons x l ih =>
    rw [List.forall_mem_cons] at w
    obtain ⟨i,g⟩ := w.1
    have h := g.constant f
    exact Lattice.add ⟨i,by grind⟩ (ih w.2)
end Boundary36
