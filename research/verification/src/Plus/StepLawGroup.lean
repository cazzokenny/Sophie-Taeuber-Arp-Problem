import Plus.StepLawParabola
open Poly Peel Gaps05
namespace Curve05
set_option maxHeartbeats 1200000
variable {A B : Rat} {P Q R : Point A B}

theorem undoOther (s : Smooth A B) (P Q : Point A B) : plus P (plus (opp P) Q)=Q := by
  have h := undoSum s (opp P) Q
  rw [negTwice,commute s _ P] at h
  exact h

theorem associativeNode (s : Smooth A B) (P Q R : Node A B) :
    plus (plus P.pt Q.pt) R.pt=plus P.pt (plus Q.pt R.pt) := by
  by_cases e : P.x=R.x
  · rcases Node.alternatives e with rfl|rfl
    · rw [commute s Q.pt P.pt,commute s (plus P.pt Q.pt)]
    change plus (plus P.pt Q.pt) (opp P.pt)=plus P.pt (plus Q.pt (opp P.pt))
    rw [undoSum s,commute s Q.pt,undoOther s]
  rcases joinCases s P Q with ⟨eq,z⟩|⟨U,m,h,a⟩
  · rw [z,leftId,eq];exact (undoOther s _ _).symm
  rcases joinCases s Q R with ⟨eq,z⟩|⟨V,n,k,b⟩
  · rw [z,rightId,eq,commute s P.pt Q.pt]
    exact undoSum s Q.pt P.pt
  rw [a,b,commute s P.pt V.pt]
  exact insideEq s h k e

theorem associative (s : Smooth A B) (P Q R : Point A B) :
    plus (plus P Q) R=plus P (plus Q R) := by
  cases P with
  | infinity => rw [leftId,leftId]
  | affine x y f =>
    cases Q with
    | infinity => rw [rightId,leftId]
    | affine a b g =>
      cases R with
      | infinity => rw [rightId,rightId]
      | affine u v h => exact associativeNode s ⟨x,y,f⟩ ⟨a,b,g⟩ ⟨u,v,h⟩

theorem tangentEq (s : Smooth A B) {x y : Rat} (e : On A B x y) (h : y≠0) :
    xread (plus (.affine x y e) (.affine x y e))=tangent A B x y := by
  let u : Node A B := ⟨x,y,e⟩
  have d : u≠u.neg := by
    intro z
    have k : y= -y := congrArg Node.y z
    grind
  change xread (plus u.pt u.pt)=_
  rw [joinEq s (Join.make (angleChord d))]
  simp only [Node.pt,out,xread,hit,u,angle,if_true,tangent]
  grind

def group (s : Smooth A B) : Law A B where
  add := plus
  assoc := associative s
  lzero := leftId
  rzero := rightId
  vertical := by
    intro x f
    let P : Node A B := ⟨x,0,f⟩
    have q : P.neg=P := Node.equal rfl (by show -(0:Rat)=0;grind)
    have t := vertical P
    rw [q] at t;exact t
  slopeRule := fun _ _ => tangentEq s

def canonical (p : Nat) : Family p := fun _ _ h => group (smooth h)

theorem cancelLeft (s : Smooth A B) (e : plus P Q=plus P R) : Q=R := by
  rw [←undoSum s P Q,e,undoSum s]

theorem inverseUnique (s : Smooth A B) (e : plus P Q=.infinity) : Q=opp P :=
  cancelLeft s (e.trans (invSum _).symm)

theorem exchange (s : Smooth A B) (P Q R S : Point A B) :
    plus (plus P Q) (plus R S)=plus (plus P R) (plus Q S) := by
  rw [associative s,←associative s Q R S,commute s Q R,associative s,associative s]

theorem negSum (s : Smooth A B) (P Q : Point A B) :
    opp (plus P Q)=plus (opp P) (opp Q) := by
  symm
  apply inverseUnique s
  rw [exchange s,invSum,invSum,leftId]
#print axioms associative
end Curve05
