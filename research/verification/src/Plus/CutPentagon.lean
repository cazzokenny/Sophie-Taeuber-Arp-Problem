import Plus.CutResult
import Plus.Four
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
namespace Cut20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}


def bit (a : Int) : Nat := if 0<a then 1 else 0

theorem countBits (q : Box) :
    Poly.sides q=bit (q.e-q.a-q.c)+bit (q.b+q.d-q.f)+bit (q.b+q.c-q.e)+
      bit (q.a+q.d-q.e)+bit (q.f-q.b-q.c)+bit (q.f-q.a-q.d) := by
  have g (l : List Int) : (l.filter (fun i => decide (0<i))).length=(l.map bit).sum := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      by_cases h : 0<i
      · simp [h,ih,show bit i=1 by exact if_pos h,Nat.add_comm]
      simp [h,ih,show bit i=0 by exact if_neg h]
  rw [Poly.sides,g];simp only [Poly.edges,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil];omega

theorem fiveEdges (h : Poly.sides q=5) (j : q.b+q.c=q.e ∨ q.a+q.d=q.f) :
    0<q.e-q.a-q.c ∧ 0<q.b+q.d-q.f ∧ 0<q.a+q.d-q.e ∧ 0<q.f-q.b-q.c := by
  rw [countBits] at h;unfold bit at h;grind

theorem bySides (h : Caps C D k) (a : Poly.sides C=5) (b : Poly.sides D=5) :
    StrictCaps C D k := by
  obtain ⟨_,u,v,w,z⟩ := h
  have := fiveEdges a (.inl (by omega))
  have := fiveEdges b (.inr (by omega))
  unfold StrictCaps;omega

theorem axesSides (i : Nat) (q : Box) : Poly.sides (axes i q)=Poly.sides q := by
  rw [countBits,countBits]
  unfold axes;split
  · rfl
  split
  · simp only [mirror,show q.e-q.c-q.a=q.e-q.a-q.c by omega,
      show q.d+q.b-q.f=q.b+q.d-q.f by omega,show q.d+q.a-q.e=q.a+q.d-q.e by omega,
      show q.c+q.b-q.e=q.b+q.c-q.e by omega,show q.f-q.d-q.a=q.f-q.a-q.d by omega,
      show q.f-q.c-q.b=q.f-q.b-q.c by omega];omega
  simp only [swapZ,show q.a-q.e- -q.d=q.a+q.d-q.e by omega,
    show q.f+ -q.c-q.b=q.f-q.b-q.c by omega,show q.f+ -q.d-q.a=q.f-q.a-q.d by omega,
    show q.e+ -q.c-q.a=q.e-q.a-q.c by omega,show q.b-q.f- -q.d=q.b+q.d-q.f by omega,
    show q.b-q.e- -q.c=q.b+q.c-q.e by omega];omega
end Cut20
