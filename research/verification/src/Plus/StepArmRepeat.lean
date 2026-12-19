import Plus.StepArmBisection
open Poly Peel Junction
open Few (SepX SepY SepZ Part Central)
namespace Arm05
set_option maxHeartbeats 2200000
variable {p q r : Box} {s w h : Int} {k : Nat}


variable {t : Int} {ps : List Box}

theorem Pair.yCase (g : Pair s k w h t p q) (v : w<t)
    (m : (k:Int)*(w*h)=12*s^2) (hp : IsPrime k) (z : 0<s) (l : 11≤k) (e : p.d≤q.c) :
    ∃ b,4*b=h ∧ p=tile w b 0 := by
  have a := g.bounds v
  have c := g.rev.bounds v
  have u := g.first.1;have j := g.second.1;unfold Box.ok at u j
  by_cases y : p.d+w≤t
  · have f : p=tile w p.d 0 := by
      apply Junction.ext g.first.1 (by simp only [tile,Box.ok];omega)
      intro y
      have n := g.slices y
      have := y.low;have := y.high
      simp only [Box.has,cap,tile,Int.min_eq_left (Int.le_of_lt v)] at n ⊢;omega
    have L := g.first.2;rw [f] at L
    simp only [tile,Box.area] at L
    have J := Int.mul_pos (show (0:Int)<k by omega) (show 0<w by omega)
    exact ⟨p.d,Int.eq_of_mul_eq_mul_left (show (k:Int)*w≠0 by omega) (by grind),f⟩
  have f : q=⟨0,t-p.d,p.d,t,p.d,t⟩ := by
    apply Junction.ext g.second.1 (by simp only [Box.ok];omega)
    intro y
    have n := g.slices y
    have := y.low;have := y.high
    simp only [Box.has,cap,Int.min_eq_left (Int.le_of_lt v)] at n ⊢;omega
  have L := g.second.2;rw [f] at L
  simp only [Box.area] at L
  exact False.elim (noTip hp l z (x:=t-p.d) (by omega) (by grind))

theorem Pair.before (g : Pair s k w h t p q) (v : w<t) (b : 2*t=w+h)
    (m : (k:Int)*(w*h)=12*s^2) (d : Rigid s k 4 w h) (hp : IsPrime k)
    (z : 0<s) (l : 11≤k) (e : Few.Before p q) :
    ∃ y,4*y=h ∧ p=tile w y 0 := by
  rcases e with x|y|r
  · exact False.elim (g.xCase v b m d l x)
  · exact g.yCase v m hp z l y
  exact False.elim (g.zCase v d hp z l r)

theorem repeated (v : w<t) (b : 2*t=w+h) (m : (k:Int)*(w*h)=12*s^2)
    (d : Rigid s k 4 w h) (hp : IsPrime k) (z : 0<s) (l : 11≤k)
    (u : Part s k (cap w h t) ps) (e : ps.length=2) :
    ∃ y,4*y=h ∧ tile w y 0∈ps := by
  match ps with
  | [p,q] =>
    have good (x) (r : x∈[p,q]) : Good s k x :=
      ⟨u.ok x r,by have a := u.areas x r;unfold Junction.weight at a;grind⟩
    have g : Pair s k w h t p q := by
      refine ⟨good p (by simp),good q (by simp),?_⟩
      intro a;have := u.cover a;simp only [mass,Box.ind] at this;grind
    have f : ∀ x,p.has x → ¬q.has x := by
      intro x;have := u.cover x;simp only [mass,Box.ind] at this;grind
    rcases Few.separate g.first.1 g.second.1 f with i|i
    · obtain ⟨y,a,t⟩ := g.before v b m d hp z l i
      exact ⟨y,a,by simp [t]⟩
    obtain ⟨y,a,t⟩ := g.rev.before v b m d hp z l i
    exact ⟨y,a,by simp [t]⟩
  | [] => simp at e
  | [_] => simp at e
  | _::_::_::_ => simp at e
#print axioms repeated

end Arm05
