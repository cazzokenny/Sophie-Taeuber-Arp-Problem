import Plus.StepArmTrio
open Poly Peel Junction
open Few (SepX SepY SepZ Part Central)
namespace Arm05
set_option maxHeartbeats 2200000
variable {p q r : Box} {s w h : Int} {k : Nat}

open Few (rotate)
def half (w h : Int) (p : Box) := move (turn (turn (turn p))) w h

theorem Trio.half (g : Board s k w h p q r) : Board s k w h (Arm05.half w h p) (Arm05.half w h q) (Arm05.half w h r) := by
  have rotated := (((g.map rotate).map rotate).map rotate).map (Few.shift w h)
  rwa [show move (turn (turn (turn (tile w h 0)))) w h=tile w h 0 by
    simp only [turn,move,tile,Box.mk.injEq];omega] at rotated
theorem Trio.mirror (g : Board s k w h p q r) : Board s k h w (Poly.mirror p) (Poly.mirror q) (Poly.mirror r) :=
  by
    have z := g.map Few.reflect
    rwa [show Poly.mirror (tile w h 0)=tile h w 0 by simp [Poly.mirror,tile,Int.add_comm]] at z

theorem Trio.split (g : Board s k w h p q r) (t : Cell) :
    ((tile w h 0).has t ↔ p.has t ∨ q.has t ∨ r.has t) ∧
    (p.has t → ¬q.has t ∧ ¬r.has t) := by
  have := g.all t;simp only [mass,Box.ind] at this;grind
theorem Trio.bounds (g : Board s k w h p q r) :
    0≤p.a ∧ p.b≤w ∧ 0≤p.c ∧ p.d≤h ∧ 0≤p.e ∧ p.f≤w+h := by
  have bds := coordinates g.first.1 (q:=tile w h 0) (fun t v => (g.split t).1.mpr (.inl v))
  simp only [tile] at bds;omega

theorem Trio.cover (g : Board s k w h p q r) {x y z : Int}
    (a : 0≤x) (b : x<w) (c : 0≤y) (d : y<h) (l : x+y≤z) (u : z≤x+y+1) :
    let t := (⟨x,y,z,l,u⟩ : Cell)
    p.has t ∨ q.has t ∨ r.has t :=
  (g.split _).1.mp (by simp only [tile,Box.has];omega)

theorem Trio.cut (g : Board s k w h p q r) {b a : Box}
    (v : b.ok) (e : ∀ t, p.has t ↔ b.has t) (m : Central a)
    (filling : ∀ t, a.has t ↔ (tile w h 0).has t ∧ ¬b.has t) : False := by
  have f : p=b := Junction.ext g.first.1 v e
  have h : Covers a [q,r] := by
    intro t;have y := g.all t
    simp only [mass,Box.ind,filling,←e] at y ⊢;grind
  have y := g.second.2
  have i := g.third.2
  have j := Int.mul_pos g.pos g.pos
  have K := g.big
  refine g.qa (Few.bisect m g.second.1 g.third.1 h ?_ ?_)
  · exact Int.lt_of_mul_lt_mul_left (a:=k) (by grind) (by omega)
  exact Int.eq_of_mul_eq_mul_left (show (k:Int)≠0 by omega) (by grind)

theorem Trio.noLeft (g : Board s k w h p q r) (a : p.b≤q.a) (b : p.b≤r.a) : False := by
  have f := g.bounds;have d := g.first.1;unfold Box.ok at d
  apply g.cut (b:=tile p.b h 0) (a:=move (tile (w-p.b) h 0) p.b 0)
  · simp only [Box.ok,tile];omega
  · intro t
    have h := (g.split t).1
    have := t.low;have := t.high
    simp only [Box.has,tile] at h ⊢;omega
  · simp only [Central,move,tile];omega
  intro t;have := t.low;have := t.high
  simp only [Box.has,tile,move];omega
theorem Trio.axis (g : Board s k w h p q r) : SepX p q ∨ SepY p q ∨ SepZ p q := by
  have u := Few.separate g.first.1 g.second.1 (fun t e => ((g.split t).2 e).1)
  unfold Few.Before at u;unfold SepX SepY SepZ;omega

theorem Trio.xx (g : Board s k w h p q r) (a : SepX p q) (b : SepX p r) : False := by
  have y := g.first.1;unfold Box.ok at y
  rcases a with a|a <;> rcases b with b|b
  · exact g.noLeft a b
  · exact g.cycle.cycle.noLeft b (by omega)
  · exact g.swap.noLeft a (by omega)
  apply g.half.noLeft <;> simp only [Arm05.half,move,turn] <;> omega

theorem Trio.yy (g : Board s k w h p q r) (a : SepY p q) (b : SepY p r) : False :=
  g.mirror.xx a b
end Arm05
