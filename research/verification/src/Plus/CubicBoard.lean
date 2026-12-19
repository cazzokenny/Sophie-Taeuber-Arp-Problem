import Plus.SmallBoard
import Plus.CubicFrame
open Poly Junction Peel
namespace Three.Grid
set_option maxHeartbeats 2200000
open Few (bisect Central Before)
variable {p q r : Box} {s H : Int}

def NoY (s H : Int) :=
  ∀ u v : Int, 0<u → u+v≤H → 3*(s-u)*v=s*H → 3*u*(2*v+u)=2*s*H → False

structure Suitable (s H : Int) : Prop where
  pos : 0<s
  high : 0<H
  left : 2*s*H<3*s^2
  right : 2*s*H<3*H^2
  diag : ∀ u : Int, 0<u → 3*u^2≠2*s*H
  one : NoY s H
  two : NoY H s

theorem Suitable.swap (f : Suitable s H) : Suitable H s := by
  refine ⟨f.high,f.pos,?_,?_,?_,f.two,f.one⟩
  · have := f.right;grind
  · have := f.left;grind
  intro u l h;exact f.diag u l (by grind)

def Good (s H : Int) (p : Box) := p.ok ∧ 3*p.area=2*s*H
structure Board (s H : Int) (p q r : Box) : Prop where
  suit : Suitable s H
  first : Good s H p
  second : Good s H q
  third : Good s H r
  pq : ¬Cong p q
  qa : ¬Cong q r
  ap : ¬Cong r p
  all : Covers (tile s H 0) [p,q,r]

theorem Board.pos (g : Board s H p q r) : 0<s := g.suit.pos
theorem Board.high (g : Board s H p q r) : 0<H := g.suit.high
theorem Board.cycle (g : Board s H p q r) : Board s H q r p := by
  refine ⟨g.suit,g.second,g.third,g.first,g.qa,g.ap,g.pq,?_⟩
  intro t;have h := g.all t;simp only [mass] at h ⊢;omega
theorem Board.swap (g : Board s H p q r) : Board s H q p r := by
  refine ⟨g.suit,g.second,g.first,g.third,fun t => g.pq t.symm,fun t => g.ap t.symm,
    fun t => g.qa t.symm,?_⟩
  intro t;have h := g.all t;simp only [mass] at h ⊢;omega
theorem Board.rev (g : Board s H p q r) : Board s H p r q := g.cycle.swap.cycle.cycle


theorem Board.map {S T : Int} (g : Board s H p q r) {f : Box → Box} (m : Few.Action f)
    (b : Suitable S T) (y : f (tile s H 0)=tile S T 0) (z : s*H=S*T) :
    Board S T (f p) (f q) (f r) := by
  have h (x : Box) (k : Good s H x) : Good S T (f x) :=
    ⟨m.ok _ k.1,by rw [←(m.iso x).sameArea];have := k.2;grind⟩
  have d (x y : Box) (n : ¬Cong x y) (u : Cong (f x) (f y)) : False :=
    n ((m.iso x).trans (u.trans (m.iso y).symm))
  refine ⟨b,h p g.first,h q g.second,h r g.third,d _ _ g.pq,d _ _ g.qa,d _ _ g.ap,?_⟩
  intro t
  obtain ⟨u,e⟩ := m.cell t
  have v := g.all u
  rw [←y]
  simp only [mass,Box.ind,e] at v ⊢;exact v

def half (s H : Int) (p : Box) := move (turn (turn (turn p))) s H
theorem Board.half (g : Board s H p q r) :
    Board s H (Grid.half s H p) (Grid.half s H q) (Grid.half s H r) := by
  have action {f g : Box → Box} (a : Few.Action f) (b : Few.Action g) :
      Few.Action (fun p => g (f p)) := by
    refine ⟨fun p => (a.iso p).trans (b.iso _),fun p h => b.ok _ (a.ok p h),?_⟩
    intro t;obtain ⟨u,h⟩ := b.cell t;obtain ⟨v,e⟩ := a.cell u
    exact ⟨v,fun p => (h _).trans (e p)⟩
  apply g.map (action (action (action Few.rotate Few.rotate) Few.rotate) (Few.shift s H)) g.suit _ rfl
  simp only [turn,move,tile,Box.mk.injEq];omega

theorem Board.mirror (g : Board s H p q r) :
    Board H s (Poly.mirror p) (Poly.mirror q) (Poly.mirror r) := by
  apply g.map Few.reflect g.suit.swap _ (Int.mul_comm _ _)
  simp only [Poly.mirror,tile,Box.mk.injEq];grind
theorem Board.split (g : Board s H p q r) (t : Cell) :
    ((tile s H 0).has t ↔ p.has t ∨ q.has t ∨ r.has t) ∧
    (p.has t → ¬q.has t ∧ ¬r.has t) := by
  have := g.all t;simp only [mass,Box.ind] at this;grind
theorem Board.bounds (g : Board s H p q r) :
    0≤p.a ∧ p.b≤s ∧ 0≤p.c ∧ p.d≤H ∧ 0≤p.e ∧ p.f≤s+H := by
  have h := coordinates g.first.1 (q:=tile s H 0) (fun t v => (g.split t).1.mpr (.inl v))
  simp only [tile] at h;omega

theorem Board.cover (g : Board s H p q r) {x y z : Int}
    (a : 0≤x) (b : x<s) (c : 0≤y) (d : y<H) (l : x+y≤z) (u : z≤x+y+1) :
    let t := (⟨x,y,z,l,u⟩ : Cell)
    p.has t ∨ q.has t ∨ r.has t :=
  (g.split _).1.mp (by simp only [tile,Box.has];omega)

theorem Board.cut (g : Board s H p q r) {b a : Box}
    (v : b.ok) (e : ∀ t, p.has t ↔ b.has t) (m : Central a)
    (w : ∀ t, a.has t ↔ (tile s H 0).has t ∧ ¬b.has t) : False := by
  have f : p=b := Junction.ext g.first.1 v e
  have h : Covers a [q,r] := by
    intro t;have y := g.all t
    simp only [mass,Box.ind,w,←e] at y ⊢;grind
  have y := g.second.2
  have i := g.third.2
  have j := Int.mul_pos g.pos g.high
  exact g.qa (bisect m g.second.1 g.third.1 h (by grind) (by omega))

theorem Board.noLeft (g : Board s H p q r) (a : p.b≤q.a) (b : p.b≤r.a) : False := by
  have f := g.bounds;have d := g.first.1;unfold Box.ok at d
  apply g.cut (b:=tile p.b H 0) (a:=move (tile (s-p.b) H 0) p.b 0)
  · simp only [Box.ok,tile];omega
  · intro t
    have h := (g.split t).1
    have := t.low;have := t.high
    simp only [Box.has,tile] at h ⊢;omega
  · simp only [Central,move,tile];omega
  intro t;have := t.low;have := t.high
  simp only [Box.has,tile,move];omega
#print axioms Board.noLeft
end Three.Grid
