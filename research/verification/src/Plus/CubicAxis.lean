import Plus.CubicBoard
open Poly Peel Junction
namespace Three.Grid
open Few (Before)
set_option maxHeartbeats 2600000
variable {p q r : Box} {s H : Int}
theorem Board.noLow (g : Board s H p q r) (a : p.f≤q.e) (b : p.f≤r.e) : False := by
  have f := g.bounds
  have h := g.first.1;unfold Box.ok at h
  have h1 : 0<p.f := by omega
  have l := g.pos;have dH := g.high
  have m := g.first.2
  have t : p=⟨0,min p.f s,0,min p.f H,0,p.f⟩ := by
    refine Junction.ext g.first.1 (by simp only [Box.ok];omega) ?_
    intro t
    have z := (g.split t).1
    have := t.low;have := t.high
    constructor
    · intro e;have := z.mpr (.inl e)
      simp only [Box.has,tile] at e this ⊢;omega
    intro v
    simp only [Box.has] at v
    have y := z.mp (by simp only [Box.has,tile];omega)
    rcases y with e|e|e
    · exact e
    all_goals unfold Box.has at e;omega
  rw [t] at m
  simp only [Box.area] at m

  by_cases d : p.f≤s
  · rw [Int.min_eq_left d] at m
    by_cases e : p.f≤H
    · rw [Int.min_eq_left e] at m
      exact g.suit.diag _ h1 (by grind)
    rw [Int.min_eq_right (by omega : H≤p.f)] at m
    have := Int.mul_pos dH (show 0<p.f-H by omega)
    have := g.suit.right;grind
  rw [Int.min_eq_right (by omega : s≤p.f)] at m
  by_cases e : p.f≤H
  · rw [Int.min_eq_left e] at m
    have := Int.mul_pos l (show 0<p.f-s by omega)
    have := g.suit.left;grind
  rw [Int.min_eq_right (by omega : H≤p.f)] at m
  have := Int.mul_pos l dH
  have := Int.mul_nonneg (show 0≤s+H-p.f by omega) (show 0≤p.f-H by omega)
  have := Int.mul_nonneg (show 0≤s by omega) (show 0≤p.f-s by omega)
  grind

def SepX (p q : Box) := p.b≤q.a ∨ q.b≤p.a
def SepY (p q : Box) := p.d≤q.c ∨ q.d≤p.c
def SepZ (p q : Box) := p.f≤q.e ∨ q.f≤p.e

theorem Board.axis (g : Board s H p q r) : SepX p q ∨ SepY p q ∨ SepZ p q := by
  have u := Few.separate g.first.1 g.second.1 (fun t e => ((g.split t).2 e).1)
  unfold Before at u;unfold SepX SepY SepZ;omega

theorem Board.xx (g : Board s H p q r) (a : SepX p q) (b : SepX p r) : False := by
  have y := g.first.1;unfold Box.ok at y
  have c := g.noLeft
  have d := g.half.noLeft
  have e := g.swap.noLeft
  have f := g.cycle.cycle.noLeft
  simp only [Grid.half,move,turn,SepX] at *;grind

theorem Board.yy (g : Board s H p q r) (a : SepY p q) (b : SepY p r) : False :=
  g.mirror.xx a b

theorem Board.zz (g : Board s H p q r) (a : SepZ p q) (b : SepZ p r) : False := by
  have y := g.first.1;unfold Box.ok at y
  have c := g.noLow
  have d := g.half.noLow
  have e := g.swap.noLow
  have f := g.cycle.cycle.noLow
  simp only [Grid.half,move,turn,SepZ] at *;grind
#print axioms Board.zz
end Three.Grid
