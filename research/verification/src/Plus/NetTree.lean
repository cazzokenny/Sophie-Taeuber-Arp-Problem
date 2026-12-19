import Plus.NetDelta
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}

variable {s a b e f : Int} {k : Nat} {ps : List Box} {F : Gates} {x y z : V} {i j : D}

variable {c : Graph} {cs : List Graph}
def Hub (c : Graph) (x : V) := ∀y∈c.nodes,c.adj x y → Only c y x
def Remote (c : Graph) (F : Gates) (x : V) (i : D) :=
  ∃y∈c.nodes,c.link x i y ∧ Arms F y (rev i)

theorem leafOther (g : Placed p c) (n : y∈c.nodes) (l : c.link x i y)
    (h : Only c y x) (w : c.wall y j) (k : j≠rev i) : Full c j y := by
  obtain ⟨z,t⟩ := g.linkAt n w
  apply Full.finish t
  intro m;have := h _ m ⟨_,t⟩;subst z
  exact k (sameDir (g.points t) (g.points (Graph.turnLink l)))

theorem forkLegs (f : Fork (c.wall y)) (k : StraightFree c y) (s : c.wall y j) :
    c.wall y (nxt (nxt j)) ∧ c.wall y (rev (nxt j)) := by
  have a := k E;have b := k N;have e := k L
  unfold Fork at f
  cases j <;> simp only [nxt,rev] at * <;> grind

theorem remote (a : Atlas (hex s) ps cs) (m : c∈cs) (h : Clean c) (t : Hub c x)
    (n : x∈c.nodes) (w : c.wall x i) (u : ¬Full c i x) : Remote c (gate ps) x i := by
  have g := a.placed _ m
  obtain ⟨y,l⟩ := g.linkAt n w
  have j : y∈c.nodes := Classical.byContradiction (fun p => u (.finish l p))
  have o := t _ j ⟨_,l⟩
  have b (d : D) (r : c.wall y d) (p : d≠rev i) := leafOther g j l o r p
  have k : StraightFree c y := by
    intro d r e
    by_cases f : d=rev i
    · subst d;rw [flipDir] at e
      exact u (.more l (b i e (anti i)))
    by_cases v : rev d=rev i
    · have z := congrArg rev v;simp only [flipDir] at z;subst d
      exact u (.more l (b _ r f))
    exact h.1 _ j d (b _ r f) (b _ e v)
  have f := forkLegs (forkOf (a.angular m j) k) k (Graph.hereLink (Graph.turnLink l))
  exact ⟨_,j,l,beamOf a m (b _ f.1 (by cases i <;> decide)),
    beamOf a m (b _ f.2 (by cases i <;> decide))⟩

theorem hubNoStraight (a : Atlas (hex s) ps cs) (m : c∈cs) (h : Clean c) (t : Hub c x)
    (n : x∈c.nodes) (g : Meter s k (gate ps)) (p : IsPrime k) (o : 11≤k) :
    StraightFree c x := by
  intro i r b
  have z (d : D) (l : c.wall x d) (f : Full c (rev d) x) : False := by
    have u : ¬Full c d x := fun w => h.1 _ n d w f
    obtain ⟨y,j,q,_⟩ := remote a m h t n l u
    exact leafStop (a.placed _ m) h j (a.angular m j) (t _ j ⟨_,q⟩) (Graph.turnLink q) (.more (Graph.turnLink q) f)
  have u : ¬Full c i x := fun l => z _ b (by rw [flipDir];exact l)
  obtain ⟨y,j,l,q⟩ := remote a m h t n r u
  obtain ⟨v,w,f,e⟩ := remote a m h t n b (z _ r)
  rw [flipDir] at e
  have side := (linkWall a m (Graph.turnLink f)).glue (by rw [flipDir];exact linkWall a m l)
  rw [flipDir] at side
  exact blockTwin p o i g ((a.placed _ m).core _ w) ((a.placed _ m).core _ j) side e q

end Net45
