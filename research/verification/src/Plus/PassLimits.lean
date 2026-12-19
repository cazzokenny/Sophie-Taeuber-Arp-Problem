import Plus.PassInsert
open Poly Poly.Edge Contact Fork
open Two20
open Rail20
namespace Path20
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w : Int} {ps : List Box} {q C D : Box}

variable (H : Data p s k ps C D)
include H

/-- The three remaining relative positions when the bottom of D is
above the top of C. A shared endpoint is still possible in this test. -/
def InsertCase (s k : Int) (p : Nat) (ps : List Box) (C D : Box) :=
  ∃ u : Int,s≤2*u ∧ u<s ∧ (p:Int)*k*u=s^2 ∧
    C.d-D.c= -2*u ∧ dx C D k= -u ∧ dz C D k= -u ∧
    (beforeC ps s C=beforeD ps s k D ∨ beforeC ps s C+k=beforeD ps s k D ∨
     beforeD ps s k D+k=beforeC ps s C)

def SideCase (s k : Int) (ps : List Box) (C D : Box) :=
  2*(C.d-D.c)=s ∧ topRank ps s C=baseRank ps s k D ∧
    ((2*dx C D k= -s ∧ dz C D k=s) ∨ (dx C D k=s ∧ 2*dz C D k= -s))

theorem classify (h : (p:Int)=3*m+r) (v : r=1 ∨ r=2) (a : (p:Int)*k≤r*s) :
    ((p:Int)*k=r*s ∧ Layout s k m p ps C D) ∨
    (r=2 ∧ (p:Int)*k=2*s ∧ SideCase s k ps C D) ∨
    (r=2 ∧ InsertCase s k p ps C D) := by
  have o := H.g.side;have := H.l.lower
  rcases reduction H.g H.e H.cap h v a (by omega) with ⟨w,b⟩|⟨l,u,f,g,j,z⟩
  · exact .inl ⟨w,layoutOfAligned H.l H.g H.e H.cap h v b⟩
  rcases z with ⟨x,y,i⟩|b
  · exact .inr (.inr ⟨l,u,f,g,j,i,x,y,inserting H (by omega)⟩)
  obtain ⟨e,d,w⟩ := removing H (by omega)
  have q : 2*u=s := by omega
  have t : (p:Int)*k=2*s := Int.eq_of_mul_eq_mul_right (show s≠0 by omega) (by rw [←q] at j ⊢;grind)
  exact .inr (.inl ⟨l,t,by omega,e,by omega⟩)

theorem strictFailure (h : (p:Int)=3*m+r) (v : r=1 ∨ r=2) (a : (p:Int)*k<r*s) :
    r=2 ∧ InsertCase s k p ps C D ∧ C.d<0 ∧ 0<D.c ∧
      s<D.c-C.d ∧ s<(p:Int)*k := by
  rcases classify H h v (by omega) with ⟨eq,_⟩|⟨i,j,_⟩|⟨i,f⟩
  · omega
  · subst r;omega
  rw [i] at a
  refine ⟨i,f,?_⟩
  obtain ⟨u,b,c,d,e,_⟩ := f
  have := H.g.side;have := bounds H
  have r1 := Int.mul_lt_mul_of_pos_right (show (p:Int)*k<2*s by omega) (show 0<u by omega)
  have v1 : s<2*u := by
    apply Int.lt_of_mul_lt_mul_left _ (show 0≤s by omega);grind
  have r2 := Int.mul_lt_mul_of_pos_left c H.g.side
  have v2 : s<(p:Int)*k := by
    apply Int.lt_of_mul_lt_mul_right _ (show 0≤u by omega);grind
  omega

theorem firstResidue (h : (p:Int)=3*m+1) : s≤(p:Int)*k ∧
    ((p:Int)*k=s → Layout s k m p ps C D) := by
  by_cases a : (p:Int)*k≤s
  · rcases classify H h (.inl rfl) (by omega) with ⟨e,u⟩|⟨i,_⟩|⟨i,_⟩
    · exact ⟨by omega,fun _ => u⟩
    · omega
    · omega
  omega

theorem inOrder (h : (p:Int)=3*m+r) (v : r=1 ∨ r=2) (d : D.c≤C.d) :
    r*s≤(p:Int)*k ∧ ((p:Int)*k=r*s →
      Layout s k m p ps C D ∨ (r=2 ∧ SideCase s k ps C D)) := by
  have b := H.g.side
  by_cases a : (p:Int)*k≤r*s
  · rcases classify H h v a with ⟨e,u⟩|⟨i,j,w⟩|⟨i,o,f,_,_,g,_⟩
    · exact ⟨by omega,fun _ => .inl u⟩
    · subst r;exact ⟨by omega,fun _ => .inr ⟨rfl,w⟩⟩
    · omega
  omega
end Path20
