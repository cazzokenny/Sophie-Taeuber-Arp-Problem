import Plus.StepLawThird
namespace Curve05
set_option maxHeartbeats 1400000
variable {A B m : Rat} {P Q R : Node A B}

def sumN (P Q : Node A B) : Point A B :=
  if h : Q=P.neg then .infinity else (out P Q (angle P Q) (angleChord h)).pt

def plus : Point A B → Point A B → Point A B
  | .infinity, Q => Q
  | P, .infinity => P
  | .affine x y f, .affine a b g => sumN ⟨x,y,f⟩ ⟨a,b,g⟩

def opp : Point A B → Point A B
  | .infinity => .infinity
  | .affine x y f => (Node.neg ⟨x,y,f⟩).pt

theorem joinEq (s : Smooth A B) (l : Join P Q R m) : plus P.pt Q.pt=R.pt := by
  change sumN P Q=R.pt
  have h := l.chord.allowed s
  unfold sumN
  rw [dif_neg h,Join.unique s (Join.make (angleChord h)) l]

theorem vertical (P : Node A B) : plus P.pt P.neg.pt=.infinity := by
  change sumN P P.neg=.infinity
  unfold sumN;rw [dif_pos rfl]

theorem negTwice (P : Point A B) : opp (opp P)=P := by
  cases P with
  | infinity => rfl
  | affine x y f => exact congrArg Node.pt (Node.back ⟨x,y,f⟩)

theorem invSum (P : Point A B) : plus P (opp P)=.infinity := by
  cases P with
  | infinity => rfl
  | affine x y f => exact vertical ⟨x,y,f⟩

theorem leftId (P : Point A B) : plus .infinity P=P := by cases P <;> rfl
theorem rightId (P : Point A B) : plus P .infinity=P := by cases P <;> rfl

theorem joinCases (s : Smooth A B) (P Q : Node A B) :
    (Q=P.neg ∧ plus P.pt Q.pt=.infinity) ∨
      ∃ R m, Join P Q R m ∧ plus P.pt Q.pt=R.pt := by
  by_cases u : Q=P.neg
  · subst Q;exact .inl ⟨rfl,vertical P⟩
  have j := Join.make (angleChord u)
  exact .inr ⟨_,_,j,joinEq s j⟩

theorem commute (s : Smooth A B) (P Q : Point A B) : plus P Q=plus Q P := by
  cases P with
  | infinity => rw [leftId,rightId]
  | affine x y e =>
    cases Q with
    | infinity => rfl
    | affine a b f =>
      let p : Node A B := ⟨x,y,e⟩
      let q : Node A B := ⟨a,b,f⟩
      change plus p.pt q.pt=plus q.pt p.pt
      rcases joinCases s p q with ⟨z,h⟩|⟨r,m,t,k⟩
      · have u := vertical p.neg
        rw [p.back] at u
        rw [h,z,u]
      rw [k,joinEq s t.swap]

theorem undoSum (s : Smooth A B) (P Q : Point A B) : plus (plus P Q) (opp P)=Q := by
  cases P with
  | infinity => rw [leftId];exact rightId _
  | affine x y e =>
    cases Q with
    | infinity => exact invSum _
    | affine a b f =>
      let p : Node A B := ⟨x,y,e⟩
      let q : Node A B := ⟨a,b,f⟩
      change plus (plus p.pt q.pt) p.neg.pt=q.pt
      rcases joinCases s p q with ⟨z,h⟩|⟨r,m,t,k⟩
      · rw [h,z,leftId]
      rw [k,joinEq s t.undo]
end Curve05
