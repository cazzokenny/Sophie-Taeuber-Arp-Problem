import Plus.StepQuadMirror
import Plus.StepArmSlope
open Poly HalfNet Junction Peel Arm05
namespace Quad05
open HalfNet.D
set_option maxHeartbeats 3000000
variable {ps : List Box} {v w u : V} {P p q r : Box} {d e : D}

variable {s x y : Int} {k : Nat}

theorem proper (g : Few.Part s k P ps) (a : 0<s) (n : 2≤ps.length)
    (i : p∈ps) : p≠P := by
  intro eq
  have u := g.areas _ i
  have t := g.weightOf
  rw [eq] at u
  simp only [weight,Int.natCast_one,Int.mul_one] at u t
  have m := Int.mul_pos a a
  have h : (ps.length:Int)=1 := Int.eq_of_mul_eq_mul_right (show 6*s^2≠0 by grind) (by grind)
  omega

/-- Follow the tile containing the acute corner, including when its first
interior side starts at the far end of a complete side of the parent. -/
theorem origin (b : Web (tile x y 0) ps) (i : 0<x) (j : 0<y)
    (proper' : ∀ p∈ps,p≠tile x y 0)
    (side : ¬Side ps x y) (diag : ¬Slant ps x y) :
    ∃ v,Place (tile x y 0) ps v := by
  obtain ⟨p,m,h⟩ := b.cover ⟨0,0,0,by decide,by decide⟩ (by simp only [tile,Box.has];omega)
  have g := b.ok _ m
  have r := b.inside _ m
  simp only [Box.has,Box.ok,Inside,tile] at h g r
  by_cases u : p.b<x ∧ p.b<p.f
  · have a : Start (tile x y 0) ⟨p.b,0⟩ N := by
      simp only [Start,A,B,rev,nxt,tile,Box.has];omega
    have e : ray ps ⟨p.b,0⟩ N := boxSeam b m (by left;simp only [A,B,rev,nxt,Box.has];omega)
    rcases boxLaunch b a e with l|⟨v,_,k⟩
    · apply False.elim;apply side;left;refine ⟨p.b,by omega,by omega,?_⟩
      intro q z
      have f := l _ z;have t := b.inside _ z;have o := b.ok _ z
      simp only [stopAt,V.z,Inside,tile,Box.ok] at f t o;omega
    exact ⟨v,k⟩
  by_cases t : p.d<y ∧ p.d<p.f
  · have a : Start (tile x y 0) ⟨0,p.d⟩ E := by
      simp only [Start,A,B,rev,nxt,tile,Box.has];omega
    have e : ray ps ⟨0,p.d⟩ E := boxSeam b m (by right;simp only [A,B,rev,nxt,Box.has];omega)
    rcases boxLaunch b a e with l|⟨v,_,k⟩
    · apply False.elim;apply side;right;refine ⟨p.d,by omega,by omega,?_⟩
      intro q z
      have f := l _ z;have bq := b.inside _ z;have o := b.ok _ z
      simp only [stopAt,V.z,Inside,tile,Box.ok] at f bq o;omega
    exact ⟨v,k⟩
  have eq : p.f<x+y := by
    by_cases d : p.f<x+y
    · exact d
    apply False.elim;apply proper' p m
    cases p;simp only [tile,Box.mk.injEq] at *;omega
  let l := min x p.f
  have e : Start (tile x y 0) ⟨l,p.f-l⟩ L := by
    simp only [Start,A,B,rev,nxt,tile,Box.has,l];omega
  have z : ray ps ⟨l,p.f-l⟩ L := boxSeam b m (by left;simp only [A,B,rev,nxt,Box.has,l];omega)
  rcases boxLaunch b e z with q|⟨v,_,k⟩
  · apply False.elim;apply diag;refine ⟨p.f,by omega,eq,?_⟩
    intro a m1
    have f := q _ m1;have c := b.inside _ m1;have o := b.ok _ m1
    simp only [stopAt,V.z,l,Inside,tile,Box.ok] at f c o;omega
  exact ⟨v,k⟩
#print axioms origin

end Quad05
