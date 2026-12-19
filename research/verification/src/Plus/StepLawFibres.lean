import Plus.StepLawKummer
open Gaps05
namespace Curve05
set_option maxHeartbeats 1200000
variable {A B : Rat} {P Q R : Point A B} {p : Nat} {i j : Int}

theorem twoAgree (h : Parameters p i j) {P Q : Point (left p i) (right p i j)}
    (e : dbl P=dbl Q) :
    ∃ T ∈ torsionList _ _, P=plus Q T := by
  have s := smooth h
  refine ⟨plus P (opp Q),(killedIff h _).mp ?_,?_⟩
  · rw [dblAdd s,dblOpp s,e,invSum]
  rw [commute s P,undoOther s]

theorem upToSign (e : xread P=xread Q)
    (z : ∃ R : Node A B, Q=R.pt ∧ R.x≠0) : P=Q ∨ P=opp Q := by
  obtain ⟨R,rfl,d⟩ := z
  cases P with
  | infinity => exact False.elim (d e.symm)
  | affine x y f =>
    let L : Node A B := ⟨x,y,f⟩
    rcases Node.alternatives (P:=R) (Q:=L) e.symm with r|r
    · exact .inl (congrArg Node.pt r.symm)
    exact .inr (congrArg Node.pt r)

theorem fibre (h : Parameters p i j) {P Q : Point (left p i) (right p i j)}
    (e : xread (dbl P)=xread (dbl Q)) (d : xread (dbl Q)≠0) :
    ∃ T ∈ torsionList _ _, Related P (plus Q T) := by
  have s := smooth h
  have good (M : Point (left p i) (right p i j)) (t : xread M≠0) :
      ∃ R : Node _ _, M=R.pt ∧ R.x≠0 := by
    cases M with
    | infinity => exact False.elim (t rfl)
    | affine x y f => exact ⟨⟨x,y,f⟩,rfl,t⟩
  rcases upToSign e (good _ d) with u|u
  · obtain ⟨T,a,b⟩ := twoAgree h u
    exact ⟨T,a,by rw [b];exact Related.refl _⟩
  rw [←dblOpp s] at u
  obtain ⟨T,a,b⟩ := twoAgree h u
  exact ⟨T,a,by rw [b];exact Related.offset s (Related.symm s (Related.negative s Q)) T⟩
end Curve05
