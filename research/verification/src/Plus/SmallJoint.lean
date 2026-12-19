import Plus.SmallAxis
open Poly Junction Peel
namespace Few
set_option maxHeartbeats 1500000
variable {p q r : Box} {s : Int}

theorem Trio.wrong (g : Board s p q r) (x : q.b≤p.a) (y : r.d≤p.c) (z : SepZ q r) : False := by
  have s1 := g.pos
  have l := g.first.1;have m := g.second.1;have n := g.third.1
  have a := g.bounds;have b := g.cycle.bounds;have c := g.cycle.cycle.bounds
  unfold Box.ok at l m n
  have A := g.cover (x:=0) (y:=s-1) (z:=s-1) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have B := g.cover (x:=s-1) (y:=0) (z:=s-1) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  simp only [Box.has] at A B;unfold SepZ at z;omega

theorem Trio.joined (g : Board s p q r) (x : q.b≤p.a) (y : p.d≤r.c) (z : SepZ q r) :
    0<p.a ∧ p.a<s ∧ 0<p.d ∧ p.d<s ∧ q.f=p.a+p.d ∧ r.e=p.a+p.d := by
  have s1 := g.pos
  have l := g.first.1;have m := g.second.1;have n := g.third.1
  have a := g.bounds;have b := g.cycle.bounds;have c := g.cycle.cycle.bounds
  unfold Box.ok at l m n
  have A := g.cover (x:=p.a-1) (y:=p.d-1) (z:=p.a+p.d-1) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have B := g.cover (x:=p.a) (y:=p.d) (z:=p.a+p.d) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  simp only [Box.has] at A B;unfold SepZ at z;omega

theorem Trio.rightBox (g : Board s p q r) (x : q.b≤p.a) (y : p.d≤r.c)
    (z : SepZ q r) : 3*(s-p.a)*p.d=s^2 := by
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

theorem Trio.leftTrap (g : Board s p q r) (x : q.b≤p.a) (y : p.d≤r.c)
    (z : SepZ q r) (l : p.a+p.d≤s) : 3*p.a*(2*p.d+p.a)=2*s^2 := by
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
#print axioms Trio.leftTrap
end Few
