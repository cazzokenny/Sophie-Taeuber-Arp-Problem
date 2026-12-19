import Plus.NetCycle
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}

variable {s a b e f : Int} {k : Nat} {ps : List Box} {F : Gates} {x y z : V} {i j : D}

def Binary (p : Box) (F : Gates) := ∃q r : Box,q.ok ∧ r.ok ∧ Shut F q ∧ Shut F r ∧
    ∀t,(p.has t ↔ q.has t ∨ r.has t) ∧ (q.has t → ¬r.has t)
def belowCut (q : Box) (a : Int) : Box :=
  ⟨q.a,a,max q.c (q.e-a),q.d,q.e,min q.f (a+q.d)⟩
def aboveCut (q : Box) (a : Int) : Box :=
  ⟨a,q.b,q.c,min q.d (q.f-a),max q.e (a+q.c),q.f⟩
theorem separateX (ok : p.ok) (o : Local F) (t : Deep p v) (cap : ∀x d,F x d → both p x d)
    (l : Beam F v N) (r : Beam F v S) : Binary p F := by
  have k (u : Cell) : ((belowCut p v.x).has u ↔ p.has u ∧ u.x<v.x) ∧
      ((aboveCut p v.x).has u ↔ p.has u ∧ v.x≤u.x) := by
    have := u.low;have := u.high
    simp only [belowCut,aboveCut,Box.has,Deep,V.z] at *;omega
  have safe (x : V) (d : D) (f : F x d) :
      ((A x d).x<v.x ↔ (B x d).x<v.x) := by
    cases d <;> simp only [A,B,nxt,rev] <;> try rfl
    · have h : x.x≠v.x := by
        intro a
        by_cases y : v.y≤x.y
        · apply l _ _ f;cases x;cases v;simp only [ahead,toward,V.mk.injEq] at *;omega
        exact r (step x N) (by cases v;simp only [step,toward,ahead,V.mk.injEq] at *;omega)
          (by exact o.back _ _ f)
      omega
    have h : x.x≠v.x := by
      intro a
      by_cases y : x.y≤v.y
      · apply r _ _ f;cases x;cases v;simp only [ahead,toward,V.mk.injEq] at *;omega
      apply l (step x S) _ (o.back _ _ f)
      cases v;simp only [step,toward,ahead,V.mk.injEq] at *;omega
    omega
  refine ⟨belowCut p v.x,aboveCut p v.x,?_,?_,?_,?_,?_⟩
  · simp only [belowCut,Box.ok,Deep,V.z] at *;omega
  · simp only [aboveCut,Box.ok,Deep,V.z] at *;omega
  · intro x d f;rw [(k _).1,(k _).1]
    exact fun h => ⟨(cap _ _ f).2,(safe x d f).mp h.2⟩
  · intro x d f;rw [(k _).2,(k _).2]
    have := safe x d f;intro h;exact ⟨(cap _ _ f).2,by omega⟩
  intro u;rw [(k _).1,(k _).2];grind

theorem undoShut (u : Shut (rotate F) q) : Shut F (unturn q) := by
  intro v d f l
  rw [(rotated _ v d).2,cancel']
  rw [(rotated _ v d).1,cancel'] at l
  exact u _ _ (by rw [rotate,undoSpin,pn];exact f) l
theorem Binary.undo (t : Binary (turn p) (rotate F)) : Binary p F := by
  obtain ⟨a,b,h,l,u,w,k⟩ := t
  refine ⟨unturn a,unturn b,?_,?_,undoShut u,undoShut w,?_⟩
  · simp only [unturn,Box.ok] at *;omega
  · simp only [unturn,Box.ok] at *;omega
  intro t
  have := t.low;have := t.high
  have r := k ⟨-t.y-1,t.z,t.x,by omega,by omega⟩
  simp only [turn,unturn,Box.has] at r ⊢;grind

theorem chordSplit (d : D) : ∀{p : Box} {v : V} {F : Gates}, p.ok → Local F →
    (∀x i,F x i → both p x i) → Deep p v → Beam F v d → Beam F v (rev d) → Binary p F := by
  have move {p : Box} {F : Gates} (k : ∀x i,F x i → both p x i) :
      ∀x i,rotate F x i → both (turn p) x i := by
    intro v j t
    have f := k _ _ (show F (undo v) (prev j) from t)
    rwa [spun,unspin,np] at f
  have dp {p : Box} {v : V} (h : Deep p v) : Deep (turn p) (spin v) := by
    simp only [Deep,V.z,spin,turn] at *;omega
  induction d using fromEast with
  | h =>
    intro p v F u o k f l r
    exact Binary.undo (separateX (turnOk u) (rotateLocal o) (dp f) (move k) l.rot r.rot)
  | t d ih =>
    intro p v F u o k f l r
    exact Binary.undo (ih (turnOk u) (rotateLocal o) (move k) (dp f) l.rot (by rw [commute];exact r.rot))

end Net45
