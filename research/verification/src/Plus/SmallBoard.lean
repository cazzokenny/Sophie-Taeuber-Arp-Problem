import Plus.SmallTrio
open Poly Peel Junction
namespace Few
set_option maxHeartbeats 1700000
variable {p q r : Box} {s : Int}
def half (s : Int) (p : Box) := move (turn (turn (turn p))) s s

theorem Trio.half (g : Board s p q r) : Board s (Few.half s p) (Few.half s q) (Few.half s r) := by
  have h := (((g.map rotate).map rotate).map rotate).map (Few.shift s s)
  rwa [show move (turn (turn (turn (tile s s 0)))) s s=tile s s 0 by
    simp only [turn,move,tile,Box.mk.injEq];omega] at h
theorem Trio.mirror (g : Board s p q r) : Board s (Poly.mirror p) (Poly.mirror q) (Poly.mirror r) :=
  g.map Few.reflect

theorem Trio.split (g : Board s p q r) (t : Cell) :
    ((tile s s 0).has t ↔ p.has t ∨ q.has t ∨ r.has t) ∧
    (p.has t → ¬q.has t ∧ ¬r.has t) := by
  have := g.all t;simp only [mass,Box.ind] at this;grind
theorem Trio.bounds (g : Board s p q r) :
    0≤p.a ∧ p.b≤s ∧ 0≤p.c ∧ p.d≤s ∧ 0≤p.e ∧ p.f≤2*s := by
  have h := coordinates g.first.1 (q:=tile s s 0) (fun t v => (g.split t).1.mpr (.inl v))
  simp only [tile] at h;omega

theorem Trio.cover (g : Board s p q r) {x y z : Int}
    (a : 0≤x) (b : x<s) (c : 0≤y) (d : y<s) (l : x+y≤z) (u : z≤x+y+1) :
    let t := (⟨x,y,z,l,u⟩ : Cell)
    p.has t ∨ q.has t ∨ r.has t :=
  (g.split _).1.mp (by simp only [tile,Box.has];omega)

theorem Trio.cut (g : Board s p q r) {b a : Box}
    (v : b.ok) (e : ∀ t, p.has t ↔ b.has t) (m : Central a)
    (w : ∀ t, a.has t ↔ (tile s s 0).has t ∧ ¬b.has t) : False := by
  have f : p=b := Junction.ext g.first.1 v e
  have h : Covers a [q,r] := by
    intro t;have y := g.all t
    simp only [mass,Box.ind,w,←e] at y ⊢;grind
  have y := g.second.2
  have i := g.third.2
  have j := Int.mul_pos g.pos g.pos
  exact g.qa (bisect m g.second.1 g.third.1 h (by grind) (by omega))

theorem Trio.noLeft (g : Board s p q r) (a : p.b≤q.a) (b : p.b≤r.a) : False := by
  have f := g.bounds;have d := g.first.1;unfold Box.ok at d
  apply g.cut (b:=tile p.b s 0) (a:=move (tile (s-p.b) s 0) p.b 0)
  · simp only [Box.ok,tile];omega
  · intro t
    have h := (g.split t).1
    have := t.low;have := t.high
    simp only [Box.has,tile] at h ⊢;omega
  · simp only [Central,move,tile];omega
  intro t;have := t.low;have := t.high
  simp only [Box.has,tile,move];omega
#print axioms Trio.noLeft
end Few
