import Plus.StepArmBoard
open Poly Peel Junction
open Few (SepX SepY SepZ Part Central)
namespace Arm05
set_option maxHeartbeats 2200000
variable {p q r : Box} {s w h : Int} {k : Nat}


theorem tooHigh (d : Size s k w h) (o : w≤h) {u : Int} (l : h≤u) (v : u≤w+h)
    (e : (k:Int)*(2*w*h-(w+h-u)^2)=6*s^2) : False := by
  have A := Int.mul_nonneg (show 0≤h-(w+h-u) by omega) (show 0≤w by omega)
  have B := Int.mul_nonneg (show 0≤w-(w+h-u) by omega) (show 0≤w+h-u by omega)
  have f : w*h≤2*w*h-(w+h-u)^2 := by grind
  have j := Int.mul_le_mul_of_nonneg_left f (show (0:Int)≤k by omega)
  have q := d.mass
  have t := Int.mul_pos d.pos d.pos
  grind

theorem Trio.low (g : Board s k w h p q r) (d : Size s k w h) (o : w≤h)
    (a : p.f≤q.e) (b : p.f≤r.e) :
    w<p.f ∧ p.f<h ∧ p=⟨0,w,0,p.f,0,p.f⟩ ∧ (k:Int)*(w*(2*p.f-w))=6*s^2 := by
  have f := g.bounds
  have y := g.first.1;unfold Box.ok at y
  have l := d.wide
  have m := g.first.2
  have t : p=⟨0,min p.f w,0,min p.f h,0,p.f⟩ := by
    refine Junction.ext g.first.1 (by simp only [Box.ok];omega) ?_
    intro t
    have z := (g.split t).1
    have := t.low;have := t.high
    constructor
    · intro e;have := z.mpr (.inl e)
      simp only [Box.has,tile] at e this ⊢;omega
    intro v
    simp only [Box.has] at v
    have j := z.mp (by simp only [Box.has,tile];omega)
    rcases j with e|e|e
    · exact e
    all_goals unfold Box.has at e;omega
  rw [t] at m
  simp only [Box.area] at m
  by_cases u : p.f≤w
  · rw [Int.min_eq_left u,Int.min_eq_left (by omega : p.f≤h)] at m
    exact False.elim (noTip d.prime d.big d.pos (x:=p.f) (by omega) (by grind))
  rw [Int.min_eq_right (by omega : w≤p.f)] at m t
  by_cases j : h≤p.f
  · rw [Int.min_eq_right j] at m
    exact False.elim (tooHigh d o j f.2.2.2.2.2 (by grind))
  rw [Int.min_eq_left (by omega : p.f≤h)] at m t
  exact ⟨by omega,by omega,t,by grind⟩

theorem Trio.onTop (g : Board s k w h p q r) (a : p.f≤q.e) (b : p.f≤r.e) (x : q.f≤r.e) :
    False := by
  have P := g.first.2
  have R := g.third.2
  have L := g.big
  have S := Int.mul_pos g.pos g.pos
  have M := g.half.third
  have O := g.half.ap
  have E : p.area=(Arm05.half w h r).area :=
    Int.eq_of_mul_eq_mul_left (show (k:Int)≠0 by omega) (P.trans M.2.symm)
  have V : 0<p.area := Int.lt_of_mul_lt_mul_left (a:=k) (by grind) (by omega)
  have D : Cong p (Arm05.half w h p) :=
    .trans (.turn _) (.trans (.turn _) (.trans (.turn _) (.move _ _ _)))
  by_cases m : p.f≤w+h-r.e
  · have u : p=Arm05.half w h r := by
      apply Few.included g.first.1 M.1 _ V E
      intro t z
      have n := (g.split t).1.mpr (.inl z)
      rcases (g.half.split t).1.mp n with f|f|f
      · have := g.cycle.bounds;have o := g.second.1
        simp only [Arm05.half,move,turn,Box.has,Box.ok] at f z o;omega
      · simp only [Arm05.half,move,turn,Box.has] at f z;omega
      exact f
    exact O (u ▸ D : Cong (Arm05.half w h r) (Arm05.half w h p))
  have u : Arm05.half w h r=p := by
    apply Few.included M.1 g.first.1 _ (by omega) E.symm
    intro t z
    have n := (g.half.split t).1.mpr (.inr (.inr z))
    rcases (g.split t).1.mp n with f|f|f
    · exact f
    all_goals simp only [Arm05.half,move,turn,Box.has] at z f;omega
  exact O (u ▸ D : Cong (Arm05.half w h r) (Arm05.half w h p))

end Arm05
