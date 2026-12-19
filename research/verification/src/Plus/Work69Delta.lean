import Plus.Work69Arithmetic
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Floor69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

variable {a e f t : Int} {F : Gates}

/-- Three strict support inequalities give 2(e−a)<3s. This also
excludes triangles whose sides have intermediate junctions. -/
theorem noWedge (u : Range k) (g : Meter s k F)
    (l : Deep (hex s) x) (r : Deep (hex s) y) (m : Deep (hex s) z)
    (i : Wall F x E y) (j : Wall F y L z) (w : Wall F z S x) : False := by
  obtain ⟨a,t⟩ := x
  obtain ⟨e,t'⟩ := y
  obtain ⟨a',f⟩ := z
  have eq : t=t' := i.1.1
  have eq' : a'=a := w.1.1
  subst t' a'
  obtain ⟨n,_,_,q⟩ := wedgePaid g l r m i j w
  have h : a<e := i.1.2
  have y : e+t=a+f := j.1.1
  simp only [Deep,hex,V.z] at l r m
  unfold Junction.weight at q
  rw [show (wedge a t e).area=(e-a)^2 by simp only [wedge,Box.area];grind] at q
  exact shortMass u g.pos (by omega : 0<e-a) (by omega) q

theorem delta (u : Range k) (d : D) :
    ∀{F : Gates} {x y z : V} {i j : D},Meter s k F →
    Deep (hex s) x → Deep (hex s) y → Deep (hex s) z →
    Wall F x d y → Wall F y i z → Wall F z j x → rev d≠i → rev j≠d → False := by
  induction d using fromEast with
  | h =>
    intro F x y z i j g l r m w a b h e
    rcases triangleDirs w.1 a.1 b.1 h e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact noWedge u g l r m w a b
    exact noWedge u g.neg (dneg r) (dneg l) (dneg m) (w.back g.loc).neg
      (b.back g.loc).neg (a.back g.loc).neg
  | t d ih =>
    intro F x y z i j g l r m w a b h e
    apply ih g.rot (dspin l) (dspin r) (dspin m) w.rot a.rot b.rot <;>
      rw [commute] <;> intro q <;> have := congrArg prev q <;> simp only [pn] at this <;> contradiction

theorem noTriangle (u : Range k) (a : Atlas (hex s) ps cs)
    (g : Meter s k (gate ps)) (m : c∈cs) : NoTriangle c := by
  have p := a.placed c m
  intro x l y r z t d i j b h w e _ f
  exact delta u d g (p.core _ l) (p.core _ r) (p.core _ t)
    (sideWall a m b) (sideWall a m h) (sideWall a m w) e f

theorem clean (u : Range k) (g : Dissection s k ps) :
    (¬HasChord s (gate ps)) ∧ NoFullY s (gate ps) := by
  obtain ⟨y,d⟩ := separator g (by have := u.1;omega) u.2
  refine ⟨?_,fun v m i f h => y (Arm05.beams g.valid ⟨v,m,i,f,h⟩)⟩
  rintro ⟨v,m,i,l,r⟩
  exact d (Narrow04.toLine g.valid m l r)

theorem regular (u : Range k) (g : Dissection s k ps)
    (a : Atlas (hex s) ps cs) (m : c∈cs) : Regular c := by
  obtain ⟨f,y⟩ := clean u g
  have p := a.placed _ m
  have t := inputGrid (Join20.equalOfPerfect g)
  refine ⟨⟨?_,?_⟩,noTriangle u a (measuring t.1 g.side t.2) m⟩
  · exact fun _ n d l r => f ⟨_,p.core _ n,d,beamOf a m l,beamOf a m r⟩
  exact fun _ n d l r w => y _ (p.core _ n) d (beamOf a m l) ⟨beamOf a m r,beamOf a m w⟩

#print axioms regular

end Floor69
