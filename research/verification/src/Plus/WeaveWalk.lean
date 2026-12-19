import Plus.WeaveDrawing
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Weave
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}

/-- Reachability uses individual unit cuts. No walk can pass through
the outer boundary. Isolated non-interface sites are never counted. -/
inductive Walk (s : Int) (ps : List Box) : V → V → Prop
  | stay (v : V) : Walk s ps v v
  | unit {x : V} {d : D} : Deep (hex s) x → Deep (hex s) (step x d) →
      cuts (hex s) ps x d → Walk s ps x (step x d)
  | join {x y z : V} : Walk s ps x y → Walk s ps y z → Walk s ps x z

theorem Walk.backwards (g : Division (hex s) ps) (h : Walk s ps v w) : Walk s ps w v := by
  induction h with
  | stay => exact .stay _
  | @unit x d a b k =>
    have t := Walk.unit b (show Deep (hex s) (step (step x d) (rev d)) by rw [reverseStep];exact a) (cutBack g k)
    rw [reverseStep] at t;exact t
  | join _ _ l r => exact r.join l

theorem betweenDeep (a : Deep (hex s) v) (b : Deep (hex s) w)
    (l : toward v d x) (r : ahead x d w) : Deep (hex s) x := by
  rcases r with rfl|r
  · exact b
  cases d <;> simp only [toward,Deep,V.z] at * <;> omega

theorem walkLine (a : Deep (hex s) v) (b : Deep (hex s) w) (f : ahead v d w)
    (h : ∀x,ahead v d x → toward x d w → cuts (hex s) ps x d) : Walk s ps v w := by
  suffices ∀n : Nat,∀y,Deep (hex s) y → ahead v d y → ahead y d w →
      orderAlong d w-orderAlong d y≤n → Walk s ps y w from
    this (orderAlong d w-orderAlong d v).toNat v a (.inl rfl) f (by omega)
  intro n
  induction n with
  | zero =>
    rintro y _ _ (rfl|t) l
    · exact .stay _
    have := increases t;omega
  | succ n ih =>
    rintro y e u (rfl|t) l
    · exact .stay _
    have j := afterStep t
    have q := along y d
    have p := betweenDeep e b q j
    have := increases q
    exact (Walk.unit e p (h y u t)).join (ih _ p (transit u (.inr q)) j (by omega))

theorem edgeWalk (a : Atlas (hex s) ps cs) (m : c∈cs)
    (p : Deep (hex s) v) (q : Deep (hex s) w) (f : c.link v d w) : Walk s ps v w := by
  have l := linkWall a m f
  apply walkLine p q (.inr l.1)
  intro x h k
  have u : Deep (hex s) x := by
    rcases h with rfl|r
    · exact p
    exact betweenDeep p q r (.inr k)
  exact ⟨allGates u _,l.2 x h k⟩

theorem walkNodes (a : Atlas (hex s) ps cs) (m : c∈cs) (l : v∈c.nodes) (r : w∈c.nodes) :
    Walk s ps v w := by
  by_cases h : Walk s ps v w
  · exact h
  have g := a.placed _ m
  obtain ⟨x,i,y,j,e,f,d,k⟩ := g.conn (Walk s ps v) ⟨v,l,.stay _⟩ ⟨w,r,h⟩
  exact (f (e.join (edgeWalk a m (g.core _ i) (g.core _ j) k))).elim

theorem walkInside (a : Atlas (hex s) ps cs) (m : c∈cs) (l : e∈c.edges) (t : e.mid x)
    (p : Deep (hex s) e.a) : Walk s ps e.a x := by
  have b := (a.placed _ m).openSeg _ l _ t
  apply walkLine p b.1 (.inr t.1)
  rintro y (rfl|z) k
  · exact a.part m ⟨e,l,.inl (.inl ⟨rfl,rfl⟩)⟩
  exact a.part m ⟨e,l,.inr ⟨⟨z,advance k (.inr t.2)⟩,.inl rfl⟩⟩

theorem walkOut (a : Atlas (hex s) ps cs) (m : c∈cs) (l : e∈c.edges) (t : e.mid x)
    (p : Deep (hex s) e.b) : Walk s ps e.b x := by
  have b := (a.placed _ m).openSeg _ l _ t
  apply walkLine p b.1 (.inr (backward t.2))
  rintro y (rfl|z) k
  · exact a.part m ⟨e,l,.inl (.inr ⟨rfl,rfl⟩)⟩
  have h := backward z;have j := backward k
  rw [flipDir] at h j
  exact a.part m ⟨e,l,.inr ⟨⟨advance t.1 (.inr j),h⟩,.inr rfl⟩⟩

theorem toNode (a : Atlas (hex s) ps cs) (m : c∈cs)
    (h : active (hex s) c.wall x) : ∃v∈c.nodes,Walk s ps v x := by
  have g := a.placed _ m
  obtain ⟨u,d,e,l,t⟩ := h
  have b := g.ends _ l
  rcases t with (⟨rfl,_⟩|⟨rfl,_⟩)|⟨i,_⟩
  · exact ⟨_,b.1.mp u,.stay _⟩
  · exact ⟨_,b.2.mp u,.stay _⟩
  rcases g.anchor _ l with i1|i2
  · exact ⟨_,i1,walkInside a m l i (b.1.mpr i1)⟩
  exact ⟨_,i2,walkOut a m l i (b.2.mpr i2)⟩

end Weave
