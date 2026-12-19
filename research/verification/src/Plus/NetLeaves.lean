import Plus.NetDense
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}

variable {c : Graph} {a b x y z : V} {i j : D}
def Clean (c : Graph) := Chordless c ∧ NoY c
def Only (c : Graph) (a b : V) := ∀v∈c.nodes,c.adj a v → v=b
def StraightFree (c : Graph) (a : V) := ∀i,c.wall a i → c.wall a (rev i) → False
def Radiant (c : Graph) (a : V) := ∀i,c.wall a i → Full c i a

theorem notRadiant (h : Clean c) (m : a∈c.nodes) (k : star (c.wall a)) (u : Radiant c a) :
    False := by
  rcases k with f|f|f|f|f
  · exact h.1 _ m E (u _ f.1) (u _ f.2)
  · exact h.1 _ m N (u _ f.1) (u _ f.2)
  · exact h.1 _ m L (u _ f.1) (u _ f.2)
  · exact h.2 _ m E (u _ f.1) (u _ f.2.1) (u _ f.2.2)
  exact h.2 _ m W (u _ f.1) (u _ f.2.1) (u _ f.2.2)

theorem unfinished (g : Placed p c) (h : Clean c) (m : a∈c.nodes) (k : star (c.wall a)) :
    ∃i b, c.link a i b ∧ b∈c.nodes ∧ ¬Full c i a := by
  apply Classical.byContradiction;intro t
  apply notRadiant h m k
  intro i w
  obtain ⟨b,l⟩ := g.linkAt m w
  by_cases n : b∈c.nodes
  · exact Classical.byContradiction (fun f => t ⟨i,b,l,n,f⟩)
  exact .finish l n

theorem leafStop (g : Placed p c) (h : Clean c) (m : a∈c.nodes) (k : star (c.wall a))
    (u : Only c a b) (l : c.link a i b) : ¬Full c i a := by
  obtain ⟨j,x,r,n,t⟩ := unfinished g h m k
  have := u x n ⟨_,r⟩;subst x
  have := sameDir (g.points l) (g.points r);subst j;exact t

theorem straightOne (g : Placed p c) (h : Clean c) (n : b∈c.nodes)
    (k : star (c.wall b)) (u : Only c a b) (v : Only c b a) (l : c.link a i x)
    (r : c.link a (rev i) y) (t : x∈c.nodes) : False := by
  have := u _ t ⟨_,l⟩;subst x
  have e : y∉c.nodes := by
    intro f;have := u _ f ⟨_,r⟩;subst y
    exact anti i (sameDir (g.points l) (g.points r))
  exact leafStop g h n k v (Graph.turnLink l) (.more (Graph.turnLink l) (.finish r e))

theorem doubleBend (g : Placed p c) (h : Clean c) (m : a∈c.nodes) (n : b∈c.nodes)
    (k : star (c.wall b)) (u : Only c a b) (v : Only c b a) : StraightFree c a := by
  intro i e f
  obtain ⟨x,l⟩ := g.linkAt m e;obtain ⟨y,r⟩ := g.linkAt m f
  by_cases tx : x∈c.nodes
  · exact straightOne g h n k u v l r tx
  by_cases ty : y∈c.nodes
  · exact straightOne g h n k u v r (by rw [flipDir];exact l) ty
  exact h.1 _ m i (.finish l tx) (.finish r ty)

theorem forkDegree (g : Placed p c) (m : a∈c.nodes) (k : StraightFree c a) : c.deg a=3 := by
  have w (d : D) : tag (c.wall a d)+tag (c.wall a (rev d))≤1 := by
    rw [←tagOr (k d)];exact (boundsTag _).2
  have i := w E;have j := w N;have l := w L
  have b := leastDegree g m
  rw [degree g m] at b ⊢
  simp only [dirs,consTot,nilTot,rev] at i j l b ⊢;omega

theorem atLeastTwo (g : Placed p c) (h : Clean c) (k : ∀v∈c.nodes,star (c.wall v)) :
    2≤c.nodes.length := by
  have l := permNonempty g
  by_cases f : c.nodes.length=1
  · obtain ⟨a,r,e,j⟩ := take1 (n:=0) f
    have := List.eq_nil_of_length_eq_zero j;subst r
    have m : a∈c.nodes := by simp [e]
    obtain ⟨_,x,r,n,_⟩ := unfinished g h m (k _ m)
    have : x=a := by simpa [e] using n
    subst x;exact (noSelf g _ ⟨_,r⟩).elim
  omega

end Net45
