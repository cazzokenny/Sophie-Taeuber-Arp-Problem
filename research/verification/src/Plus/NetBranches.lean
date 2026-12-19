import Plus.NetTree
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}

variable {s a b e f : Int} {k : Nat} {ps : List Box} {F : Gates} {x y z : V} {i j : D}

variable {c : Graph} {cs : List Graph}
def TwoExits (c : Graph) (x : V) := ∃y z,∀v∈c.nodes,c.adj x v → v=y ∨ v=z

theorem separateEnds (g : Placed q c) (d : i≠j) (f : c.link x i y) (l : c.link x j z) : y≠z := by
  intro t;subst z;exact d (sameDir (g.points f) (g.points l))

theorem atMostTwo (g : Placed q c) (b : TwoExits c x) {d : D}
    (p : Remote c F x i) (r : Remote c F x j) (t : Remote c F x d)
    (f : i≠j) (l : j≠d) (h : i≠d) : False := by
  obtain ⟨a,z,v⟩ := b
  obtain ⟨_,m,u,_⟩ := p;obtain ⟨_,n,w,_⟩ := r;obtain ⟨_,o,y,_⟩ := t
  have := separateEnds g f u w;have := separateEnds g l w y;have := separateEnds g h u y
  have := v _ m ⟨_,u⟩;have := v _ n ⟨_,w⟩;have := v _ o ⟨_,y⟩;grind

theorem singleLong (a : Atlas (hex s) ps cs) (m : c∈cs) (n : x∈c.nodes)
    (g : Meter s k (gate ps)) (p : IsPrime k) (o : 11≤k) (d : D)
    (h : Remote c (gate ps) x d) (u : Full c (nxt (nxt d)) x) (v : Full c (rev (nxt d)) x) :
    False := by
  obtain ⟨_,j,l,q⟩ := h
  exact blockTwin p o d g ((a.placed _ m).core _ n) ((a.placed _ m).core _ j)
    (linkWall a m l) ⟨beamOf a m u,beamOf a m v⟩ q

theorem twoLong (a : Atlas (hex s) ps cs) (m : c∈cs) (n : x∈c.nodes)
    (g : Meter s k (gate ps)) (p : IsPrime k) (o : 11≤k) (d : D)
    (h : Remote c (gate ps) x d) (u : Remote c (gate ps) x (nxt (nxt d)))
    (v : Full c (rev (nxt d)) x) : False := by
  obtain ⟨y,j,l,q⟩ := h
  obtain ⟨z,b,t,w⟩ := u
  let i := rev (nxt (nxt d))
  have e : nxt i=d := by cases d <;> rfl
  have f : prev i=rev (nxt d) := by cases d <;> rfl
  apply blockTrio p o i g ((a.placed _ m).core _ b) ((a.placed _ m).core _ n)
    ((a.placed _ m).core _ j) (linkWall a m (Graph.turnLink t))
  · rw [e];exact linkWall a m l
  · exact w
  · rw [f];exact beamOf a m v
  rw [e];exact q

theorem hubImpossible (a : Atlas (hex s) ps cs) (m : c∈cs) (h : Clean c) (t : Hub c x)
    (n : x∈c.nodes) (g : Meter s k (gate ps)) (p : IsPrime k) (o : 11≤k) (b : TwoExits c x) :
    False := by
  have u := forkOf (a.angular m n) (hubNoStraight a m h t n g p o)
  have opt (i : D) (w : c.wall x i) : Full c i x ∨ Remote c (gate ps) x i :=
    by by_cases k : Full c i x;exact .inl k;exact .inr (remote a m h t n w k)
  have j := singleLong a m n g p o
  have l := twoLong a m n g p o
  rcases u with ⟨a1,a2,a3⟩|⟨a1,a2,a3⟩
  · rcases opt E a1 with x1|x1 <;> rcases opt L a2 with x2|x2 <;> rcases opt S a3 with x3|x3
    · exact h.2 _ n E x1 x2 x3
    · exact j S x3 x1 x2
    · exact j L x2 x3 x1
    · exact l L x2 x3 x1
    · exact j E x1 x2 x3
    · exact l S x3 x1 x2
    · exact l E x1 x2 x3
    exact atMostTwo (a.placed _ m) b x1 x2 x3 (by decide) (by decide) (by decide)
  rcases opt W a1 with x1|x1 <;> rcases opt R a2 with x2|x2 <;> rcases opt N a3 with x3|x3
  · exact h.2 _ n W x1 x2 x3
  · exact j N x3 x1 x2
  · exact j R x2 x3 x1
  · exact l R x2 x3 x1
  · exact j W x1 x2 x3
  · exact l N x3 x1 x2
  · exact l W x1 x2 x3
  exact atMostTwo (a.placed _ m) b x1 x2 x3 (by decide) (by decide) (by decide)

end Net45
