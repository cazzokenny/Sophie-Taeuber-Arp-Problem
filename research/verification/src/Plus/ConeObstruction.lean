import Plus.ConeMap
open Std Lean.Grind
namespace Orientation.Four
set_option maxHeartbeats 1200000
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
namespace Lines
/-- For every real choice of intercepts, with no ordering condition. -/
def realizes (l : Lines K) (w : Labels) :=
  let p := l.contacts
  assigned cl0 Q0 U0 (l.x p) w.1 ∧
  assigned cl1 Q1 U1 (l.y p) w.2.1 ∧
  assigned cl2 Q2 U2 (l.z p) w.2.2.1 ∧
  assigned cl3 Q3 U3 (l.centre p) w.2.2.2

theorem originalSigns (hK : completeOrder K) :
    (original : Lines K).realizes (true,true,true,true) := by
  obtain ⟨e,a,b,c,d⟩ := layout (K:=K)
  dsimp only [realizes];rw [e,a,b,c,d]
  refine ⟨⟨ref0,iff_of_true rfl ?_⟩,⟨ref1,iff_of_true rfl ?_⟩,
    ⟨ref2,iff_of_true rfl ?_⟩,⟨ref3,iff_of_true rfl ?_⟩⟩
  · exact (form0.component hK ref0 ref0 (by unfold f0 U0;grind)).mpr (by unfold f0 U0;grind)
  · exact (form1.component hK ref1 ref1 (by unfold f1 U1;grind)).mpr (by unfold f1 U1;grind)
  · exact (form2.component hK ref2 ref2 (by unfold f2 U2;grind)).mpr (by unfold f2 U2;grind)
  · exact (form3.component hK ref3 ref3 (by unfold f3 U3;grind)).mpr (by unfold f3 U3;grind)

theorem forbiddenIntercepts (hK : completeOrder K) (l : Lines K) (w : Labels) (hw : w ∈ bad) :
    ¬l.realizes w := by
  intro h
  obtain ⟨u,v,t,_⟩ := h
  obtain ⟨a,b,c⟩ := l.boundary l.contacts l.intersections
  exact obstruction l.H w hw
    ⟨_,_,_,u.1.1,v.1.1,t.1.1,a,b,c,
    form0.translate hK ref0 (by unfold f0 U0;grind) u,
    form1.translate hK ref1 (by unfold f1 U1;grind) v,
    form2.translate hK ref2 (by unfold f2 U2;grind) t⟩

def doubledAreas (l : Lines K) : K × K × K × K :=
  let p := l.contacts
  (twice p.e0 l.vertex0 p.e1 p.c1,twice p.e1 l.vertex1 p.e2 p.c2,
   twice p.e2 l.vertex2 p.e0 p.c0,twice p.c0 p.c1 p.c2 p.c0)

theorem initialAreas : (original : Lines K).doubledAreas=(128,32,56,9) := by
  obtain ⟨e,_,_,_,_⟩ := layout (K:=K)
  dsimp only [doubledAreas];rw [e]
  simp only [initial,original,vertex0,vertex1,vertex2,twice,integral,Prod.mk.injEq];grind

/-- In particular both outer orientations of the given fixed triangle fail.
This also rules out prescriptions with specified positive areas. -/
theorem counterexample (hK : completeOrder K) :
    (original : Lines K).realizes (true,true,true,true) ∧
    (original : Lines K).doubledAreas=(128,32,56,9) ∧
    bad.length=4 ∧ bad.Nodup ∧
    (∀ w ∈ bad, ¬∃ l : Lines K, (l.H=15 ∨ l.H= -15) ∧ l.realizes w) ∧
    (∀ w ∈ bad, ∀ areas : K × K × K × K,
      ¬∃ l : Lines K, l.doubledAreas=areas ∧ l.realizes w) := by
  exact ⟨originalSigns hK,initialAreas,labels.1,labels.2,
    fun w hw ⟨l,_,g⟩ => forbiddenIntercepts hK l w hw g,
    fun w hw _ ⟨l,_,g⟩ => forbiddenIntercepts hK l w hw g⟩
#print axioms counterexample
end Lines
end Orientation.Four
