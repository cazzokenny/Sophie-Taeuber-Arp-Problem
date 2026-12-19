import Plus.StepArmLow
open Poly Peel Junction
open Few (SepX SepY SepZ Part Central)
namespace Arm05
set_option maxHeartbeats 2200000
variable {p q r : Box} {s w h : Int} {k : Nat}


theorem Trio.upperY (g : Board s k w h p q r) (d : Size s k w h) (o : w≤h)
    (a : p.f≤q.e) (b : p.f≤r.e) (x : q.d≤r.c) : False := by
  obtain ⟨l,u,P,e⟩ := g.low d o a b
  have A := g.cycle.bounds;have B := g.cycle.cycle.bounds
  have L := g.second.1;have M := g.third.1
  have W := d.wide
  unfold Box.ok at L M
  have j : q=⟨max 0 (p.f-q.d),w,p.f-w,q.d,p.f,w+q.d⟩ := by
    apply Junction.ext g.second.1 (by simp only [Box.ok];omega)
    intro t
    have z := (g.split t).1
    have := t.low;have := t.high
    constructor
    · intro y;have := z.mpr (.inr (.inl y))
      simp only [Box.has,tile] at y this ⊢;omega
    intro y
    simp only [Box.has] at y
    rcases z.mp (by simp only [Box.has,tile];omega) with f|f|f
    · unfold Box.has at f;omega
    · exact f
    unfold Box.has at f;omega
  have m := g.second.2
  rw [j] at m
  simp only [Box.area] at m
  by_cases f : q.d≤p.f
  · rw [Int.max_eq_right (by omega : 0≤p.f-q.d)] at m
    exact noTip d.prime d.big d.pos (x:=q.d+w-p.f) (by omega) (by grind)
  rw [Int.max_eq_left (by omega : p.f-q.d≤0)] at m j
  have v := d.big
  have eq : q.d=2*p.f-w := Int.eq_of_mul_eq_mul_left
    (show 2*(k:Int)*w≠0 by have := Int.mul_pos (show 0<2*(k:Int) by omega) W;omega) (by grind)
  have F := Few.flip (tile w q.d 0) p
  have Z : Few.opposite (tile w q.d 0) p=q := by
    rw [j,P];simp only [Few.opposite,turn,move,tile,Box.mk.injEq];omega
  exact g.pq (Z ▸ F)

theorem Trio.upperX (g : Board s k w h p q r) (d : Size s k w h) (o : w≤h)
    (a : p.f≤q.e) (b : p.f≤r.e) (x : q.b≤r.a) :
    0<q.b ∧ (k:Int)*(q.b*(2*h-2*p.f+q.b))=6*s^2 := by
  obtain ⟨l,u,P,e⟩ := g.low d o a b
  have A := g.cycle.bounds;have B := g.cycle.cycle.bounds
  have L := g.second.1;have M := g.third.1
  have W := d.wide
  unfold Box.ok at L M
  have j : q=⟨0,q.b,p.f-q.b,h,p.f,q.b+h⟩ := by
    apply Junction.ext g.second.1 (by simp only [Box.ok];omega)
    intro t
    have z := (g.split t).1
    have := t.low;have := t.high
    constructor
    · intro y;have := z.mpr (.inr (.inl y))
      simp only [Box.has,tile] at y this ⊢;omega
    intro y
    simp only [Box.has] at y
    rcases z.mp (by simp only [Box.has,tile];omega) with f|f|f
    · unfold Box.has at f;omega
    · exact f
    unfold Box.has at f;omega
  have m := g.second.2
  rw [j] at m
  simp only [Box.area] at m
  exact ⟨by omega,by grind⟩

end Arm05
