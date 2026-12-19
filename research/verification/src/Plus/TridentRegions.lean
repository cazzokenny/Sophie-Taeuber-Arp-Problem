import Plus.TridentWeight
open Poly Poly.Edge HalfNet
namespace Trident
set_option maxHeartbeats 2600000
variable {s a b c d : Int} {p : Nat} {ps : List Box}

def tipBox (s a b : Int) := yC s ⟨a,b⟩
def midBox (s a b c : Int) : Box :=
  ⟨a,min s (s+b+c),-s,b,max (-s) (a-s),b+c⟩

def eastLink (ps : List Box) (a b c : Int) :=
  ∀ q∈ps, q.d≤b ∨ b≤q.c ∨ q.b≤a ∨ c≤q.a ∨ q.f≤a+b ∨ c+b≤q.e
def northLink (ps : List Box) (b c d : Int) :=
  ∀ q∈ps, q.b≤c ∨ c≤q.a ∨ q.d≤b ∨ d≤q.c ∨ q.f≤b+c ∨ c+d≤q.e

/-- Two outgoing rays at P, the outward ray at Q, and segment PQ.
These conditions allow additional contacts or vertices along any of the cuts. -/
structure Arm (ps : List Box) (a b c : Int) : Prop where
  left : runs ps ⟨a,b⟩ .L
  down : runs ps ⟨a,b⟩ .S
  right : runs ps ⟨c,b⟩ .R
  edge : eastLink ps a b c

structure TripleY (s : Int) (ps : List Box) (a b c d : Int) : Prop where
  first : Junction.inside s a b
  middle : Junction.inside s c b
  last : Junction.inside s c d
  east : a<c
  north : b<d
  start : Arm ps a b c
  corner : northLink ps b c d
  out : runs ps ⟨c,d⟩ .E
  back : runs ps ⟨c,d⟩ .L

theorem TripleY.reverseArm (h : TripleY s ps a b c d) :
    Arm (ps.map backwards) (-d) (-c) (-b) := by
  constructor <;> intro q m <;> obtain ⟨r,j,rfl⟩ := List.mem_map.mp m
  · have := h.back _ j;simp only [stopAt,backwards,V.z] at *;omega
  · have := h.out _ j;simp only [stopAt,backwards,V.z] at *;omega
  · have := h.start.right _ j;simp only [stopAt,backwards,V.z] at *;omega
  · have := h.corner _ j;simp only [backwards];omega

theorem tipHas (f : Junction.inside s a b) (t : Cell) :
    (tipBox s a b).has t ↔ (hex s).has t ∧ t.x<a ∧ t.z<a+b := by
  have := t.low;have := t.high
  simp only [Box.has,tipBox,yC,V.z,hex,Junction.inside] at *
  omega

theorem midHas (f : Junction.inside s a b) (k : Junction.inside s c b) (t : Cell) :
    (midBox s a b c).has t ↔ (hex s).has t ∧ a≤t.x ∧ t.y<b ∧ t.z<b+c := by
  have := t.low;have := t.high
  simp only [Box.has,midBox,hex,Junction.inside] at *
  omega

theorem tipClosed (f : Junction.inside s a b) (g : EqualGrid s p ps) (h : Arm ps a b c) :
    closed ps (tipBox s a b) := by
  intro q m t u x y l
  rw [tipHas f] at l ⊢
  refine ⟨inFrame g m y,?_⟩
  have := t.low;have := t.high;have := u.low;have := u.high
  have := h.left _ m;have := h.down _ m;have := g.ok _ m
  simp only [stopAt,V.z,Box.has,Box.ok] at *
  omega

theorem midClosed (f : Junction.inside s a b) (k : Junction.inside s c b) (g : EqualGrid s p ps) (h : Arm ps a b c) (lt : a<c) :
    closed ps (midBox s a b c) := by
  intro q m t u x y l
  rw [midHas f k] at l ⊢
  refine ⟨inFrame g m y,?_⟩
  have := t.low;have := t.high;have := u.low;have := u.high
  have := h.down _ m;have := h.right _ m;have := h.edge _ m;have := g.ok _ m
  simp only [stopAt,V.z,Box.has,Box.ok] at *
  omega

theorem twoWeights (g : EqualGrid s p ps) (h : Arm ps a b c)
    (f : Junction.inside s a b) (k : Junction.inside s c b) (l : a<c) :
    (∃ i,0<i ∧ i<p ∧ Junction.weight s p i (tipBox s a b)) ∧
    (∃ i,0<i ∧ i<p ∧ Junction.weight s p i (midBox s a b c)) := by
  constructor
  · apply regionWeight g (cutBoxes (v:=⟨a,b⟩) f).2.2.1 _ (fun t x => ((tipHas f t).mp x).1) (tipClosed f g h)
    intro e;have := congrArg Box.b e
    simp only [yC,hex,Junction.inside] at *;omega
  apply regionWeight g _ _ (fun t x => ((midHas f k t).mp x).1) (midClosed f k g h l)
  · simp only [Box.ok,midBox,Junction.inside] at *;omega
  intro e;have := congrArg Box.a e
  simp only [midBox,hex,Junction.inside] at *;omega
end Trident
