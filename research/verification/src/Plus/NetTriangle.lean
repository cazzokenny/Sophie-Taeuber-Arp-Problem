import Plus.NetAdj
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}

/-- A straight side may go through suppressed or retained junctions. -/
inductive Side (c : Graph) (d : D) : V → V → Prop
  | single {x y} : c.link x d y → Side c d x y
  | join {x y z} : c.link x d y → Side c d y z → Side c d x z
/-- No non-backtracking three-sided circuit of interior interfaces.
    The vertices of a side need not be adjacent. -/
def NoTriangle (c : Graph) := ∀x∈c.nodes,∀y∈c.nodes,∀z∈c.nodes,
    ∀i j k,Side c i x y → Side c j y z → Side c k z x →
      rev i≠j → rev j≠k → rev k≠i → False

variable {c : Graph} {x y z a b : V} {i j k : D}
theorem bend (g : Placed p c) (t : c.link x i y) (u : c.link y j z) (h : x≠z) :
    rev i≠j := by
  intro m;subst j;exact h (g.determinate (Graph.turnLink t) u)
theorem independent (g : Placed p c) (h : NoTriangle c)
    (m : x∈c.nodes) (n : y∈c.nodes) (o : z∈c.nodes)
    (u : c.adj x y) (v : c.adj x z) : ¬ c.adj y z := by
  intro f
  have i : x≠z := by intro e;subst z;exact noSelf g _ v
  have j : y≠x := by intro e;subst y;exact noSelf g _ u
  have k : z≠y := by intro e;subst z;exact noSelf g _ f
  obtain ⟨_,s⟩ := u;obtain ⟨_,t⟩ := f;obtain ⟨_,r⟩ := Graph.mirror v
  exact h _ m _ n _ o _ _ _ (.single s) (.single t) (.single r)
    (bend g s t i) (bend g t r j) (bend g r s k)

/-- If two vertices have the same neighbours, opposite rays at one
    would form a straight side of a triangle through the other. -/
theorem noOpposite (g : Placed p c) (t : NoTriangle c) (d : a≠b) (mb : b∈c.nodes)
    (h : ∀x,c.adj a x → x∈c.nodes ∧ c.adj b x)
    (u : c.link a i x) (v : c.link a (rev i) y) : False := by
  obtain ⟨m,_,s⟩ := h x ⟨_,u⟩
  obtain ⟨n,_,r⟩ := h y ⟨_,v⟩
  have l := Graph.turnLink u
  have w := Graph.turnLink r
  have ne : y≠x := by
    intro f;subst y;exact anti i (sameDir (g.points u) (g.points v))
  exact t _ m _ n _ mb _ _ _ (.join l (.single v)) (.single w) (.single s)
    (bend g v w d) (bend g w s ne) (bend g s l (Ne.symm d))

def Fork (P : D → Prop) := (P E ∧ P L ∧ P S) ∨ (P W ∧ P R ∧ P N)
theorem forkOf (h : star (c.wall v)) (k : ∀d,c.wall v d → c.wall v (rev d) → False) :
    Fork (c.wall v) := by
  rcases h with a|a|a|a|a
  · exact (k E a.1 a.2).elim
  · exact (k N a.1 a.2).elim
  · exact (k L a.1 a.2).elim
  · exact .inl a
  exact .inr a
theorem pairedFork (g : Placed p c) (t : NoTriangle c) (d : a≠b)
    (ma : a∈c.nodes) (mb : b∈c.nodes) (k : star (c.wall a))
    (h : ∀x,c.adj a x → x∈c.nodes ∧ c.adj b x) : Fork (c.wall a) := by
  apply forkOf k
  intro i u v
  obtain ⟨_,e⟩ := g.linkAt ma u;obtain ⟨_,f⟩ := g.linkAt ma v
  exact noOpposite g t d mb h e f

end Net45
