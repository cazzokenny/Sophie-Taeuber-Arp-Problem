import Plus.StepQuadCount
import Plus.StepQuadTrace
open Poly HalfNet
namespace Quad05
open HalfNet.D
set_option maxHeartbeats 3000000
variable {ps : List Box} {v w u : V} {P p q r : Box} {d e : D}

theorem boxThrough (b : Quad P ps) (a : joint ps v) (c : joint ps w) (g : toward v d w)
    (h : runs ps w d) : runs ps v d := by
  intro p m
  obtain ⟨q,n,z,l,r⟩ := boxAnother b a c p
  exact clearSegment g (h _ m) l r (b.sep _ m _ n z) (b.ok _ m)
theorem boxObstruction (b : Quad P ps) (j : Place P ps v) (no : ¬star (runs ps v)) :
    ∃ d w, toward v d w ∧ Place P ps w ∧ ¬runs ps v d := by
  by_cases k : ∀ d,ray ps v d → runs ps v d
  · have t := boxAround b.toWeb j.2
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
  rcases reaches b.toWeb j.1 e with z|⟨w,r,l⟩
  · exact False.elim (y z)
  exact ⟨d,w,r,l,y⟩
theorem boxRests (b : Quad P ps) (f : Place P ps v) (g : Place P ps w)
    (r : toward v d w) (e : D) (y : ray ps v e) (n : d≠e) : runs ps v e := by
  rcases reaches b.toWeb f.1 y with t|⟨u,x,h⟩
  · exact t
  have := boxAtMostTwo b f.2 g.2 h.2 (away r) (away x)
  subst u
  exact False.elim (n (sameDir r x))

theorem boxCollision (b : Quad P ps) (f : Place P ps v) (g : Place P ps w)
    (r : toward v d w) (n : ¬star (runs ps v)) :
    ¬runs ps v d := by
  obtain ⟨e,u,h,l,k⟩ := boxObstruction b f n
  have := boxAtMostTwo b f.2 g.2 l.2 (away r) (away h)
  subst u
  rwa [sameDir r h]

theorem boxChar (b : Quad P ps) (f : Place P ps v) (g : Place P ps w)
    (r : toward v d w) (n : ¬star (runs ps v)) (m : ¬star (runs ps w)) :
    fan (runs ps v) d :=
  arms (boxAround b.toWeb f.2) n (boxRests b f g r)
    (fun h => boxCollision b g f (backward r) m (boxThrough b g.2 f.2 (backward r) h))
theorem boxBeam (b : Quad P ps) (a : joint ps v) (c : joint ps w)
    (g : toward v d w) : bridge ps v w d := by
  intro p m
  obtain ⟨q,f,k,l,r⟩ := boxAnother b a c p
  have t := b.sep _ m _ f k
  have h := b.ok _ m
  cases d <;> simp only [touch,split,toward,V.z,stopAt,rev,Box.ok] at * <;> omega

def Link (P : Box) (ps : List Box) (v w : V) (d : D) :=
  Deep P v ∧ Deep P w ∧ toward v d w ∧ fan (runs ps v) d ∧
    fan (runs ps w) (rev d) ∧ bridge ps v w d

theorem Link.back (g : Link P ps v w d) : Link P ps w v (rev d) := by
  have y : rev (rev d)=d := by cases d <;> rfl
  obtain ⟨a,b,r,f,t,c⟩ := g
  refine ⟨b,a,backward r,t,by rw [y];exact f,?_⟩
  intro p m;rw [y];exact (c p m).symm

theorem alternative (b : Quad P ps) (a : Place P ps v)
    (h : ∀ u, Deep P u → ¬star (runs ps u)) : ∃ w d, Link P ps v w d := by
  obtain ⟨d,w,r,g,_⟩ := boxObstruction b a (h _ a.1)
  exact ⟨w,d,a.1,g.1,r,boxChar b a g r (h _ a.1) (h _ g.1),
    boxChar b g a (backward r) (h _ g.1) (h _ a.1),boxBeam b a.2 g.2 r⟩

end Quad05
