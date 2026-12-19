import Plus.RayGrid
open Poly
namespace HalfNet
open D
set_option maxHeartbeats 2400000

variable {ps : List Box} {v w : V} {s : Int} {wide : Bool} {p q : Box}
theorem adjacent (v : V) (d : D) : B v (nxt d)=A v d := by cases d <;> rfl
theorem notRay {d : D} (g : ¬ray ps v d) : ∃ p ∈ ps, both p v d := by
  by_cases a : ∃ p∈ps,both p v d
  · exact a
  exact False.elim (g (fun p t h => a ⟨p,t,h⟩))

theorem four (d : D) (h : both p v d) (k : both p v (nxt d))
    (l : both p v (nxt (nxt d))) (b : touch q v) (u : split p q) : False := by
  cases d <;> simp only [both,nxt,rev,Box.has,B,A,touch,split,V.z] at * <;> omega

theorem extra (j : joint ps v) (p : Box) : ∃ q, here ps v q ∧ p≠q := by
  obtain ⟨a,b,_,u,r,_,t,_⟩ := j
  by_cases h : p=a
  · exact ⟨_,r,h ▸ t⟩
  exact ⟨_,u,h⟩

theorem bends (b : Mesh s wide ps) (j : joint ps v) (d : D) :
    ray ps v d ∨ ray ps v (nxt d) ∨ ray ps v (nxt (nxt d)) := by
  by_cases h : ray ps v d
  · exact .inl h
  by_cases g : ray ps v (nxt d)
  · exact .inr (.inl g)
  right;right
  obtain ⟨p,t,e⟩ := notRay h
  obtain ⟨q,l,r⟩ := notRay g
  have x := r.2
  rw [adjacent] at x
  have := unique b t l e.1 x
  subst q
  intro a y u
  have z := u.2
  rw [adjacent] at z
  have := unique b t y r.1 z
  subst a
  obtain ⟨q,⟨l,w⟩,f⟩ := extra j p
  exact four d e r u w (b.sep _ t _ l f)

def star (P : D → Prop) :=
  (P E ∧ P W) ∨ (P N ∧ P S) ∨ (P L ∧ P R) ∨
  (P E ∧ P L ∧ P S) ∨ (P W ∧ P R ∧ P N)
theorem around (b : Mesh s wide ps) (j : joint ps v) : star (ray ps v) := by
  have g := bends b j
  have a := g E
  have c := g N
  have d := g L
  have e := g W
  have f := g S
  have h := g R
  simp only [nxt] at a c d e f h;unfold star;grind

theorem emptyStar (P : D → Prop) (d : D) (h : star P) :
    P d ∨ P (nxt d) ∨ P (nxt (nxt d)) := by
  unfold star at h;cases d <;> simp only [nxt] <;> grind
#print axioms around
end HalfNet
