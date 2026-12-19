import Plus.BorderUnbranched
open Poly Poly.Edge Rail20
open Cut20
namespace Border19
set_option maxHeartbeats 3300000
set_option linter.unusedSectionVars false
variable {p m : Nat} {s k t a b x y u v r z i j n w : Int} {ps ds : List Box} {q C D : Box} {c : Cell}
variable {up : Bool}


/-- In this order every bottom interval agrees with the full preceding
top. A zero-length interval ends the chain. -/
inductive Chain : Int → Int → Int → List Box → Prop
  | stop {u a b} (e : a=b) : Chain u a b []
  | link {u a b q ds} (c : q.c=u) (l : q.e-q.c=a) (r : q.b=b)
      (strict : 0≤tip q ∧ tip q<bot q)
      (sides : Poly.sides q=if ds=[] then 5 else 6)
      (next : Chain q.d q.a (q.f-q.d) ds) : Chain u a b (q::ds)

theorem emptiness (h : Chain u a b ds) : ds=[] ↔ a=b := by
  cases h with
  | stop e => simp [e]
  | link c l r strict =>
    unfold bot at strict;simp;omega

variable (H : Setup p m s k t ps)
include H

theorem orderLinks {ds : List Box} {u a b : Int} (v : ∀ d∈ds,d∈exceptions ps) (f : Stream u a b ds)
    (i : a≤b) (w : b-a≤k) :
    ∃ l,ds.Perm l ∧ Chain u a b l := by
  by_cases z : ds=[]
  · subst ds
    have h := f a u
    rw [agg,seed] at h
    refine ⟨[],.nil,.stop ?_⟩
    by_cases j : a<b
    · rw [if_pos ⟨rfl,Int.le_refl _,j⟩] at h;omega
    omega
  obtain ⟨q,n,c,r,g⟩ := consume H v f w z
  obtain ⟨_,o,l₁,l₂⟩ := linkProps H (v q n)
  obtain ⟨s₁,s₂,s₃⟩ := shape o l₁ l₂ (by unfold bot;omega)
  have P := List.perm_cons_erase n
  have v' : ∀ d∈ds.erase q,d∈exceptions ps :=
    fun d m => v d (P.mem_iff.mpr (List.mem_cons_of_mem _ m))
  have F := stepStream f P c r g
  have dec := P.length_eq
  rw [List.length_cons] at dec
  obtain ⟨l',p',h⟩ := orderLinks v' F (by unfold tip at s₁;omega)
    (by unfold bot tip at s₂;omega)
  refine ⟨q::l',P.trans (.cons _ p'),.link c r g ⟨s₁,s₂⟩ ?_ h⟩
  have e : tip q=0 ↔ l'=[] := by rw [emptiness h];unfold tip;omega
  rw [s₃];split <;> split <;> grind
termination_by ds.length
decreasing_by simp only [List.length_cons] at *;omega

theorem chain : ∃ l,(exceptions ps).Perm l ∧ Chain (-s) 0 k l :=
  orderLinks H (fun _ i => i) (initial H) (by have := short H;omega) (by omega)

theorem oneShape (h : exceptions ps=[D]) :
    D.c= -s ∧ D.e= -s ∧ D.b=k ∧ D.f=D.a+D.d ∧ Poly.sides D=5 := by
  obtain ⟨l,f,r⟩ := chain H
  rw [h] at f
  have e := List.perm_singleton.mp f.symm
  subst l
  cases r with
  | link c u v _ sides next =>
    have := (emptiness next).mp rfl
    simp only [↓reduceIte] at sides;omega

end Border19
