import Plus.Work69Twin
import Plus.Work69NoTriple
import Plus.StepNarrowComponents
open Poly hiding L R
open HalfNet HalfNet.D Net45 Narrow04
namespace Path69
set_option maxHeartbeats 3300000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}
variable {s a b e f : Int} {k : Nat} {ps qs : List Box} {F : Gates} {x y z : V} {i j : D}
variable {c : Graph} {cs : List Graph}

open Trident in

theorem tripleNine (g : Meter s 9 F)
    (h : UnitArm F a b e) (j : Wall F ⟨e,b⟩ N ⟨e,f⟩)
    (u : Beam F ⟨e,f⟩ E) (v : Beam F ⟨e,f⟩ L)
    (l : Junction.inside s a b) (r : Junction.inside s e b) (t : Junction.inside s e f) : False := by
  have lo := Rat.intCast_pos.mpr g.pos
  let norm := fun t : Int => (t:Rat)/s
  have scale (t : Int) : norm t*s=(t:Rat) := Rat.div_mul_cancel (by grind)
  have neg (t : Int) : -norm t*s=((-t:Int):Rat) := by
    rw [Rat.intCast_neg,←scale t];grind
  have mono (i j : Int) (w : i<j) : norm i<norm j := by
    apply Peel.small lo;rw [scale,scale];exact Rat.intCast_lt_intCast.mpr w
  have path : Path (norm a) (norm b) (norm e) (norm f) :=
    ⟨toInside lo (scale a) (scale b) l,toInside lo (scale e) (scale b) r,
      toInside lo (scale e) (scale f) t,mono _ _ h.1.1.2,mono _ _ j.1.2⟩
  obtain ⟨x,y⟩ := armPrices g h l r (scale a) (scale b) (scale e)
  have rev (i j : Int) (w : Junction.inside s i j) : Junction.inside s (-j) (-i) := by
    unfold Junction.inside at *;omega
  have second : UnitArm (rf F) (-f) (-e) (-b) :=
    ⟨(j.back g.loc).reflect,v.reflect,u.reflect,h.2.2.2.reflect⟩
  obtain ⟨z,w⟩ := armPrices g.reflect second (rev _ _ t) (rev _ _ r) (neg f) (neg e) (neg b)
  exact Branch69.noTriple path ⟨x,y,w,z⟩

theorem axisNine (d : D) :
    ∀{F : Gates} {x y z : V}, Meter s 9 F → Deep (hex s) x → Deep (hex s) y → Deep (hex s) z →
    Wall F x d y → Wall F y (nxt d) z → Arms F x d → Beam F y (prev d) →
    Arms F z (rev (nxt d)) → False := by
  induction d using fromEast with
  | h =>
    rintro F ⟨a,b⟩ ⟨e,f⟩ ⟨u,v⟩ g l r t i j x y z
    have p1 : b=f := i.1.1;have p2 : e=u := j.1.1;subst f;subst u
    exact tripleNine g ⟨i,x.1,x.2,y⟩ j z.1 z.2 l r t
  | t d ih =>
    intro F x y z g u v w t j l f r
    apply ih g.rot (dspin u) (dspin v) (dspin w) t.rot j.rot l.rot
    · have b := f.rot;rw [np] at b;rw [pn];exact b
    rw [commute (nxt d)];exact (show Arms (rotate F) (spin z) (nxt (rev (nxt d))) from r.rot)

theorem straightNine (a : Atlas (hex s) ps cs) (m : c∈cs) (h : Clean c) (t : Hub c x)
    (n : x∈c.nodes) (g : Meter s 9 (gate ps)) :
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
  exact twinNine i g ((a.placed _ m).core _ w) ((a.placed _ m).core _ j) side e q

theorem oneNine (a : Atlas (hex s) ps cs) (m : c∈cs) (n : x∈c.nodes)
    (g : Meter s 9 (gate ps)) (d : D)
    (h : Remote c (gate ps) x d) (u : Full c (nxt (nxt d)) x) (v : Full c (rev (nxt d)) x) :
    False := by
  obtain ⟨_,j,l,q⟩ := h
  exact twinNine d g ((a.placed _ m).core _ n) ((a.placed _ m).core _ j)
    (linkWall a m l) ⟨beamOf a m u,beamOf a m v⟩ q

theorem twoNine (a : Atlas (hex s) ps cs) (m : c∈cs) (n : x∈c.nodes)
    (g : Meter s 9 (gate ps)) (d : D)
    (h : Remote c (gate ps) x d) (u : Remote c (gate ps) x (nxt (nxt d)))
    (v : Full c (rev (nxt d)) x) : False := by
  obtain ⟨y,j,l,q⟩ := h
  obtain ⟨z,b,t,w⟩ := u
  let i := rev (nxt (nxt d))
  have e : nxt i=d := by cases d <;> rfl
  have f : prev i=rev (nxt d) := by cases d <;> rfl
  apply axisNine i g ((a.placed _ m).core _ b) ((a.placed _ m).core _ n)
    ((a.placed _ m).core _ j) (linkWall a m (Graph.turnLink t))
  · rw [e];exact linkWall a m l
  · exact w
  · rw [f];exact beamOf a m v
  rw [e];exact q

theorem hubNine (a : Atlas (hex s) ps cs) (m : c∈cs) (h : Clean c) (t : Hub c x)
    (n : x∈c.nodes) (g : Meter s 9 (gate ps)) (b : TwoExits c x) :
    False := by
  have u := forkOf (a.angular m n) (straightNine a m h t n g)
  have opt (i : D) (w : c.wall x i) : Full c i x ∨ Remote c (gate ps) x i :=
    by by_cases k : Full c i x;exact .inl k;exact .inr (remote a m h t n w k)
  have j := oneNine a m n g
  have l := twoNine a m n g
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

end Path69
