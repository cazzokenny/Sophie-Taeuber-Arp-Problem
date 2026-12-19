import Plus.WeaveBounds
import Plus.NetReverse
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

def Turn (i j : D) := i≠j ∧ rev i≠j
def Fits (i j h : D) := h≠rev i ∧ h≠j ∧ star (fun d => d=rev i ∨ d=j ∨ d=h)
def Port (F : Gates) (v : V) (i j : D) := Turn i j ∧ ∃h,Fits i j h ∧ Beam F v h

theorem fourth (P : D → Prop) (a : P i) (b : P j) (u : P d) (l : P f)
    (t : i≠j) (m : i≠d) (n : j≠d) (o : f≠i) (q : f≠j) (r : f≠d) :
    4≤tot dirs (fun h => tag (P h)) := by
  have e (v : D) : tot dirs (fun h => tag (v=h))=1 := (delta ds _).trans (yes (allD v))
  have y : tot dirs (fun h => tag (i=h)+tag (j=h)+tag (d=h)+tag (f=h))=4 := by
    rw [addTot,addTot,addTot,e,e,e,e];decide
  rw [←y];apply minTot;intro z _
  unfold tag;grind

theorem spare (g : Placed p c) (m : v∈c.nodes) (sz : c.deg v=3)
    (st : star (c.wall v)) (a : c.wall v (rev i)) (b : c.wall v j) (u : rev i≠j) :
    ∃d,Fits i j d ∧ c.wall v d := by
  have k : ∃d,c.wall v d ∧ d≠rev i ∧ d≠j := by
    obtain ⟨x,y,z,r,t,l,o,n,f⟩ := g.reduced _ m
    apply Classical.byContradiction;intro h
    grind
  obtain ⟨d,h,n,o⟩ := k
  refine ⟨d,⟨n,o,?_⟩,h⟩
  have r : c.wall v=(fun f => f=rev i ∨ f=j ∨ f=d) := by
    funext f; apply propext
    constructor
    · intro t
      by_cases l : f=rev i
      · exact .inl l
      by_cases q : f=j
      · exact .inr (.inl q)
      by_cases e : f=d
      · exact .inr (.inr e)
      have := fourth _ a b h t u (Ne.symm n) (Ne.symm o) l q e
      rw [degree g m] at sz;omega
    rintro (rfl|rfl|rfl) <;> assumption
  rwa [←r]

theorem portOf (a : Atlas p ps cs) (m : c∈cs) (t : NoTriangle c)
    (r : ∀u∈c.nodes,u=v ∨ u=w ∨ u=x ∨ u=y)
    (n : v∈c.nodes) (o : x∈c.nodes) (b : y∈c.nodes)
    (ne : v≠x) (le : w≠y) (z : ¬c.adj w y) (sz : c.deg w=3)
    (e : c.link v i w) (u : c.link w j x) (k : c.adj x y) (l : c.adj y v)
    (nw : w∈c.nodes) : Port (gate ps) w i j := by
  have g := a.placed _ m
  have q := bend g e u ne
  have back := Graph.turnLink e
  obtain ⟨d,f,h⟩ := spare g nw sz (a.angular m nw) (Graph.hereLink back) (Graph.hereLink u) q
  obtain ⟨w',h'⟩ := g.linkAt nw h
  refine ⟨⟨?_,q⟩,d,f,beamOf a m (.finish h' ?_)⟩
  · intro p;subst j
    obtain ⟨_,k⟩ := k;obtain ⟨_,l⟩ := l
    exact t _ n _ o _ b _ _ _ (.join e (.single u)) (.single k) (.single l)
      (bend g u k le) (bend g k l (Ne.symm ne)) (bend g l e (Ne.symm le))
  intro m'
  rcases r _ m' with rfl|rfl|rfl|rfl
  · exact f.1 (sameDir (g.points h') (g.points back))
  · exact noSelf g _ ⟨_,h'⟩
  · exact f.2.1 (sameDir (g.points h') (g.points u))
  exact z ⟨_,h'⟩
#print axioms portOf

end Ring65
