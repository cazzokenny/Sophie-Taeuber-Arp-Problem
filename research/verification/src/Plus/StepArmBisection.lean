import Plus.StepArmCenter
open Poly Peel Junction
open Few (SepX SepY SepZ Part Central)
namespace Arm05
set_option maxHeartbeats 2200000
variable {p q r : Box} {s w h : Int} {k : Nat}


variable {t : Int}

structure Pair (s : Int) (k : Nat) (w h t : Int) (p q : Box) : Prop where
  first : Good s k p
  second : Good s k q
  slices : ∀ a : Cell,(cap w h t).has a ↔ p.has a ∨ q.has a

theorem Pair.rev (g : Pair s k w h t p q) : Pair s k w h t q p :=
  ⟨g.second,g.first,fun a => (g.slices a).trans or_comm⟩

theorem Pair.bounds (g : Pair s k w h t p q) (v : w<t) :
    0≤p.a ∧ p.b≤w ∧ 0≤p.c ∧ p.d≤t ∧ 0≤p.e ∧ p.f≤t := by
  have c := Junction.coordinates g.first.1 (q:=cap w h t) (fun u r => (g.slices u).mpr (.inl r))
  simp only [cap,Int.min_eq_left (Int.le_of_lt v)] at c;omega

theorem Pair.xCase (g : Pair s k w h t p q) (v : w<t) (b : 2*t=w+h)
    (m : (k:Int)*(w*h)=12*s^2) (d : Rigid s k 4 w h) (l : 11≤k) (e : p.b≤q.a) : False := by
  have a := g.bounds v
  have c := g.rev.bounds v
  have u := g.first.1;have j := g.second.1;unfold Box.ok at u j
  have f : p=⟨0,p.b,0,t,0,t⟩ := by
    apply Junction.ext g.first.1 (by simp only [Box.ok];omega)
    intro y
    have n := g.slices y
    have := y.low;have := y.high
    simp only [Box.has,cap,Int.min_eq_left (Int.le_of_lt v)] at n ⊢;omega
  have y := g.first.2;rw [f] at y
  simp only [Box.area] at y
  apply d.diag (2*(t-p.b)) (by omega)
  have H := congrArg (fun x : Int => (k:Int)*x^2) b
  dsimp only at H
  exact Int.eq_of_mul_eq_mul_left (show (k:Int)≠0 by omega) (by grind)

theorem Pair.zCase (g : Pair s k w h t p q) (v : w<t) (d : Rigid s k 4 w h)
    (hp : IsPrime k) (z : 0<s) (l : 11≤k) (e : p.f≤q.e) : False := by
  have a := g.bounds v
  have c := g.rev.bounds v
  have u := g.first.1;have j := g.second.1;unfold Box.ok at u j
  have f : p=cap w h p.f := by
    apply Junction.ext g.first.1 (by simp only [cap,Box.ok];omega)
    intro y
    have n := g.slices y
    have := y.low;have := y.high
    simp only [Box.has,cap,Int.min_eq_left (Int.le_of_lt v)] at n ⊢;omega
  have y := g.first.2;rw [f] at y
  rcases Int.le_total p.f w with x|x
  · rw [capSmall x] at y
    exact noTip hp l z (by omega) y
  by_cases b : p.f=w
  · rw [capSmall (by omega : p.f≤w)] at y
    exact noTip hp l z (by omega) y
  rw [capArea x] at y
  have := Int.mul_pos (Int.mul_pos (show (0:Int)<k by omega) (show 0<w by omega))
    (show 0<p.f-w by omega)
  have := d.left
  grind

end Arm05
