import Plus.RayCount
open Poly
namespace HalfNet
open D
set_option maxHeartbeats 2400000
variable {ps : List Box} {v w u : V} {s : Int} {wide : Bool} {p q : Box} {d e : D}

theorem backward (h : toward v d w) : toward w (rev d) v := by
  cases d <;> simp only [rev,toward] at * <;> omega
theorem sameDir (g : toward v d w) (h : toward v e w) : d=e := by
  cases d <;> cases e <;> first | rfl | (simp only [toward,V.z] at *;omega)

theorem clearSegment (h : toward v d w) (f : stopAt w d p)
    (l : touch q v) (r : touch q w) (a : split p q) (k : p.ok) : stopAt v d p := by
  cases d <;> simp only [stopAt,toward,V.z,touch,split,Box.ok] at * <;> omega

theorem through (b : Mesh s wide ps) (a : joint ps v) (c : joint ps w) (g : toward v d w)
    (h : runs ps w d) : runs ps v d := by
  intro p m
  obtain ⟨q,n,z,l,r⟩ := another b a c p
  exact clearSegment g (h _ m) l r (b.sep _ m _ n z) (b.ok _ m)

def fan (P : D → Prop) (d : D) :=
  (d=E ∨ d=L ∨ d=S) ∧
    ((d=E ∧ P L ∧ P S) ∨ (d=L ∧ P S ∧ P E) ∨ (d=S ∧ P E ∧ P L)) ∨
  (d=W ∨ d=R ∨ d=N) ∧
    ((d=W ∧ P R ∧ P N) ∨ (d=R ∧ P N ∧ P W) ∨ (d=N ∧ P W ∧ P R))
theorem arms {G F : D → Prop} (t : star G) (g : ¬star F)
    (l : ∀ e, G e → d≠e → F e) (u : ¬F (rev d)) : fan F d := by
  cases d <;> simp only [rev] at u
  all_goals
    have := l E;have := l W;have := l S;have := l N;have := l L;have := l R
    unfold star at t g
    simp only [fan];grind

theorem obstruction (b : Mesh s wide ps) (j : junction s wide ps v) (no : ¬star (runs ps v)) :
    ∃ d w, toward v d w ∧ junction s wide ps w ∧ ¬runs ps v d := by
  by_cases k : ∀ d,ray ps v d → runs ps v d
  · have t := around b j.2
    have := k E;have := k W;have := k S;have := k N;have := k L;have := k R
    unfold star at t no;grind
  have h : ∃ d,ray ps v d ∧ ¬runs ps v d := by
    by_cases f : ∃ d,ray ps v d ∧ ¬runs ps v d
    · exact f
    exact False.elim (k (by
      intro a l
      by_cases r : runs ps v a
      · exact r
      exact False.elim (f ⟨a,l,r⟩)))
  obtain ⟨d,e,y⟩ := h
  rcases extend b j.1 e with z|⟨w,r,l⟩
  · exact False.elim (y z)
  exact ⟨d,w,r,l,y⟩
end HalfNet
