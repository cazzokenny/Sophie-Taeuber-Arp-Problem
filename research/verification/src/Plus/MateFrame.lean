import Plus.JoinNecessity
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
open Cut20
open Join20
namespace Mate20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}

variable {N : Nat} {top : Bool} {d : Box}

variable {l : List Box} {P : Nat} {A B E₀ : Rat} {F₁ G₁ : Int → Rat}


def center (ps : List Box) := ps.filter (fun q => decide (¬moves q))

structure Frame (p N : Nat) (s k t : Int) (ps : List Box) (C D : Box) : Prop
    extends Assembly p N s k t ps where
  prime : IsPrime p
  twin : IsPrime (p+2)
  count : p=3*N+2
  pair : exceptions ps=[C,D]
  cap : Caps C D k
  spans : StrictCaps C D k
  coords : C.d=s ∧ D.c= -s ∧ C.a=t-s ∧ C.f=t+k ∧ D.e=t-s ∧ D.b=t+k
  cover : Covers (coreBox s k t) (center ps)
  thick : (p:Int)*k=2*s

theorem coreMem : q∈center ps ↔ q∈ps ∧ ¬moves q := by simp [center]

theorem splitCount (ps : List Box) :
    (center ps).length+(ps.filter (takePart true)).length+
      (ps.filter (takePart false)).length=ps.length := by
  induction ps with
  | nil => rfl
  | cons q l ih =>
    unfold center at ih ⊢
    by_cases h : moves q <;> cases v : band q <;> simp [takePart,v,h] at ih ⊢ <;> omega

theorem centerExceptions (g : EqualGrid s p ps) : exceptions (center ps)=exceptions ps := by
  unfold center exceptions;rw [List.filter_filter]
  apply List.filter_congr
  intro q m
  by_cases v : moves q
  · have h := (sortBox (g.ok _ m)).mpr (.inl v)
    simp [v,h]
  simp [v]

variable (H : Frame p N s k t ps C D)
include H

theorem fullCount : (center ps).length=N+2 := by
  have a := (square H.toAssembly true).size
  have b := (square H.toAssembly false).size
  rw [sheet,List.length_map] at a b
  have := H.grid.count;have := H.count;have := splitCount ps
  omega

theorem fixedPair : C∈center ps ∧ D∈center ps := by
  have r := inPair H.pair;have v := off H.pair H.grid
  exact ⟨coreMem.mpr ⟨r.1,v.1⟩,coreMem.mpr ⟨r.2,v.2⟩⟩

theorem uniqueCell {c : Cell} (m : q∈ps) (e : q.has c) :
    ∀ u : Box,u∈ps → u.has c → u=q := by
  intro u l h
  by_cases z : u=q
  · exact z
  have a := HalfNet.either l m z h e
  rw [H.grid.cover,Box.ind] at a;split at a <;> omega

theorem centerOK (m : q∈center ps) : q.ok ∧ Core s k t q := by
  obtain ⟨i,j⟩ := coreMem.mp m
  refine ⟨H.grid.ok _ i,?_⟩
  rcases H.loc _ i with r|⟨v,_⟩|⟨v,_⟩
  · exact r.2
  · exact (j (.inl v)).elim
  exact (j (.inr v)).elim

theorem casesAt (m : q∈center ps) : (para q ∧ still q) ∨ (¬para q ∧ (q=C ∨ q=D)) := by
  obtain ⟨a,b⟩ := coreMem.mp m
  by_cases v : para q
  · exact .inl ⟨v,((sortBox (H.grid.ok _ a)).mp v).resolve_left b⟩
  have l : q∈exceptions ps := by simp [exceptions,a,v]
  rw [H.pair] at l
  exact .inr ⟨v,by simpa using l⟩

theorem qLarge : Large (p+2) := ⟨H.twin,by have := H.count;have := H.lower;omega⟩

end Mate20
