import Plus.CubicAxis
open Poly Peel Junction
namespace Three.Grid
open Few (Before)
set_option maxHeartbeats 2600000
variable {p q r : Box} {s H : Int}
theorem Board.wrong (g : Board s H p q r) (x : q.b≤p.a) (y : r.d≤p.c) (z : SepZ q r) : False := by
  have s1 := g.pos;have s2 := g.high
  have l := g.first.1;have m := g.second.1;have n := g.third.1
  have a := g.bounds;have b := g.cycle.bounds;have c := g.cycle.cycle.bounds
  unfold Box.ok at l m n
  have A := g.cover (x:=p.a-1) (y:=p.c) (z:=p.a+p.c-1) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have B := g.cover (x:=p.a) (y:=p.c-1) (z:=p.a+p.c-1) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  simp only [Box.has] at A B;unfold SepZ at z;omega

theorem Board.joined (g : Board s H p q r) (x : q.b≤p.a) (y : p.d≤r.c) (z : SepZ q r) :
    0<p.a ∧ p.a<s ∧ 0<p.d ∧ p.d<H ∧ q.f=p.a+p.d ∧ r.e=p.a+p.d := by
  have s1 := g.pos;have s2 := g.high
  have l := g.first.1;have m := g.second.1;have n := g.third.1
  have a := g.bounds;have b := g.cycle.bounds;have c := g.cycle.cycle.bounds
  unfold Box.ok at l m n
  have A := g.cover (x:=p.a-1) (y:=p.d-1) (z:=p.a+p.d-1) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have B := g.cover (x:=p.a) (y:=p.d) (z:=p.a+p.d) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  simp only [Box.has] at A B;unfold SepZ at z;omega

theorem Board.rightBox (g : Board s H p q r) (x : q.b≤p.a) (y : p.d≤r.c)
    (z : SepZ q r) : 3*(s-p.a)*p.d=s*H := by
  obtain ⟨u,v,w,d,_,_⟩ := g.joined x y z
  have j : p=⟨p.a,s,0,p.d,p.a,s+p.d⟩ := by
    apply Junction.ext g.first.1 (by simp only [Box.ok];omega)
    intro t
    have h := (g.split t).1
    have := t.low;have := t.high
    constructor
    · intro e;have l := h.mpr (.inl e)
      simp only [Box.has,tile] at l e ⊢;omega
    intro e
    simp only [Box.has] at e
    rcases h.mp (by simp only [Box.has,tile];omega) with f|f|f
    · exact f
    all_goals unfold Box.has at f;omega
  have a := g.first.2
  rw [j] at a;simp only [Box.area] at a;grind

theorem Board.leftTrap (g : Board s H p q r) (x : q.b≤p.a) (y : p.d≤r.c)
    (z : SepZ q r) (l : p.a+p.d≤H) : 3*p.a*(2*p.d+p.a)=2*s*H := by
  obtain ⟨u,v,w,d,f,k⟩ := g.joined x y z
  have j : q=⟨0,p.a,0,p.a+p.d,0,p.a+p.d⟩ := by
    apply Junction.ext g.second.1 (by simp only [Box.ok];omega)
    intro t
    have h := (g.split t).1
    have := t.low;have := t.high
    constructor
    · intro e;have i := h.mpr (.inr (.inl e))
      simp only [Box.has,tile] at i e ⊢;omega
    intro e
    simp only [Box.has] at e
    rcases h.mp (by simp only [Box.has,tile];omega) with m|m|m
    · unfold Box.has at m;omega
    · exact m
    unfold Box.has at m;omega
  have a := g.second.2
  rw [j] at a;simp only [Box.area] at a;grind
#print axioms Board.leftTrap
end Three.Grid
