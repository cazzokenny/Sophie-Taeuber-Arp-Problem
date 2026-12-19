import Plus.StepArmBoard
open Poly Peel Junction
open Few (SepX SepY SepZ Part Central)
namespace Arm05
set_option maxHeartbeats 2200000
variable {p q r : Box} {s w h : Int} {k : Nat}

theorem Trio.wrong (g : Board s k w h p q r) (x : q.b≤p.a) (y : r.d≤p.c) (z : SepZ q r) : False := by
  have s1 := g.pos
  have l := g.first.1;have m := g.second.1;have n := g.third.1
  have a := g.bounds;have b := g.cycle.bounds;have c := g.cycle.cycle.bounds
  unfold Box.ok at l m n
  have A := g.cover (x:=p.a-1) (y:=p.c) (z:=p.a+p.c-1) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have B := g.cover (x:=p.a) (y:=p.c-1) (z:=p.a+p.c-1) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  simp only [Box.has] at A B;unfold SepZ at z;omega

theorem Trio.joined (g : Board s k w h p q r) (x : q.b≤p.a) (y : p.d≤r.c) (z : SepZ q r) :
    0<p.a ∧ p.a<w ∧ 0<p.d ∧ p.d<h ∧ q.f=p.a+p.d ∧ r.e=p.a+p.d := by
  have s1 := g.pos
  have l := g.first.1;have m := g.second.1;have n := g.third.1
  have a := g.bounds;have b := g.cycle.bounds;have c := g.cycle.cycle.bounds
  unfold Box.ok at l m n
  have A := g.cover (x:=p.a-1) (y:=p.d-1) (z:=p.a+p.d-1) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have B := g.cover (x:=p.a) (y:=p.d) (z:=p.a+p.d) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  simp only [Box.has] at A B;unfold SepZ at z;omega

theorem Trio.rightBox (g : Board s k w h p q r) (x : q.b≤p.a) (y : p.d≤r.c)
    (z : SepZ q r) : (k:Int)*((w-p.a)*p.d)=3*s^2 := by
  obtain ⟨u,v,lo,d,_,_⟩ := g.joined x y z
  have j : p=⟨p.a,w,0,p.d,p.a,w+p.d⟩ := by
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

theorem Trio.leftTrap (g : Board s k w h p q r) (x : q.b≤p.a) (y : p.d≤r.c)
    (z : SepZ q r) (l : p.a+p.d≤h) : (k:Int)*(p.a*(p.a+2*p.d))=6*s^2 := by
  obtain ⟨u,v,lo,d,f,ke⟩ := g.joined x y z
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
theorem Trio.fork (g : Board s k w h p q r) (d : Size s k w h) (x : q.b≤p.a) (y : p.d≤r.c)
    (z : SepZ q r) (l : p.a+p.d≤h) : False := by
  obtain ⟨m,u,_⟩ := g.joined x y z
  exact d.noFork m u (g.rightBox x y z) (g.leftTrap x y z l)

theorem Trio.xright (g : Board s k w h p q r) (d : Size s k w h)
    (x : q.b≤p.a) (y : SepY p r) (z : SepZ q r) : False := by
  rcases y with t|t
  · by_cases f : p.a+p.d≤h
    · exact g.fork d x t z f
    apply g.half.mirror.rev.fork d.mirror
    all_goals simp only [Arm05.half,turn,move,Poly.mirror,SepZ] at *;omega
  exact g.wrong x t z

theorem Trio.xyz (g : Board s k w h p q r) (d : Size s k w h)
    (x : SepX p q) (y : SepY p r) (z : SepZ q r) : False := by
  rcases x with t|t
  · apply g.half.xright d
    all_goals simp only [Arm05.half,turn,move,SepY,SepZ] at *;omega
  exact g.xright d t y z
end Arm05
