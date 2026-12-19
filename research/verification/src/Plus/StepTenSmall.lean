import Plus.StepTenFork
open Poly Peel Junction HalfNet Arm05 
open Few (SepX SepY SepZ Part Central)
namespace Ten04
set_option maxHeartbeats 4000000
variable {p q r : Box} {s w h t : Int} {ps qs : List Box} {v : V} {i j : Nat}

variable {n k : Nat}
theorem shortCap (G : Part s k (cap w h t) ps) (z : 0<s) (l : 0<k) (w0 : 0<w)
    (a : 0<t) (b : 2*t≤w+h) (o : w≤h) (m : (k:Int)*(w*h)=3*n*s^2) :
    0<ps.length ∧ 2*ps.length≤n := by
  have u : (cap w h t).area≤w*h := by
    rcases Int.le_total w t with u|u
    · rw [capArea u];exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [capSmall u,Int.pow_succ,Int.pow_one]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right u (by omega))
      (Int.mul_le_mul_of_nonneg_left (by omega) (by omega))
  have g := Int.mul_le_mul_of_nonneg_left u (show (0:Int)≤k by omega)
  have j := G.weightOf
  unfold Junction.weight at j
  have d := Int.mul_pos z z
  have c := Int.mul_pos (show (0:Int)<k by omega) (capPos (h:=h) a w0)
  have y : 0<(ps.length:Int) := Int.lt_of_mul_lt_mul_left (a:=6*s^2) (by grind) (by grind)
  have x : 2*(ps.length:Int)≤n := Int.le_of_mul_le_mul_left (a:=3*s^2) (by grind) (by grind)
  omega

theorem lowCap (G : Part s 10 (tile w s 0) ps) (z : 0<s) (W : 10*w=9*s)
    (N : ps.length=3) (a : 0<t) (c : 2*t≤w+s) (u : Along ps t) : False := by
  have bar : Bar s 10 3 w s := ⟨_,G,N⟩
  obtain ⟨xs,_,b⟩ := belowCap G u a (by omega)
  obtain ⟨d,_,_,_,e⟩ := bar.data z (by decide)
  obtain ⟨i,j⟩ := shortCap b z (by decide) d a c (by omega) e
  have r := b.weightOf
  rw [show xs.length=1 by omega] at r
  unfold weight at r
  norm_cast at r
  rcases Int.le_total t w with l|l
  · rw [capSmall l] at r
    exact noSquareMass (i:=1) (t:=t) z (by decide) (by decide) (by grind)
  rw [capArea l] at r
  have := Int.mul_le_mul_of_nonneg_left (show w≤2*t-w by omega) (show 0≤w by omega)
  have := congrArg (fun x : Int => x^2) W
  dsimp only at this
  have := Int.mul_pos z z
  grind

theorem noSlant (G : Part s 10 (tile w s 0) ps) (z : 0<s) (W : 10*w=9*s)
    (N : ps.length=3) : ¬ Slant ps w s := by
  rintro ⟨t,a,b,u⟩
  by_cases c : 2*t≤w+s
  · exact lowCap G z W N a c u
  exact lowCap (rotated G) z W (by simpa) (by omega) (by omega) (u.rot w s)

theorem noSide (G : Part s 10 (tile w h 0) ps) (z : 0<s) (N : ps.length=3) :
    ¬ Side ps w h := by
  intro a
  have l := sideSplit z (by decide) G a
  rcases l with ⟨x,y,i,j,_,u,p,q⟩|⟨x,y,i,j,_,u,p,q⟩
  all_goals
    have := p.data z (by decide)
    have := q.data z (by decide)
    omega

/-- The three-piece arm for k=10, in any orientation or position. -/
theorem absent (z : 0<s) (W : 10*w=9*s) (f : Cong (tile w s 0) q) :
    ¬Packed s 10 3 q := by
  intro p
  obtain ⟨xs,g,n⟩ := (packedIff f).mpr p
  rcases Quad05.smallBox g z (by decide) (by omega) (by omega) (noSquare g z) with a|a|a
  · exact noSide g z n a
  · exact noSlant g z W n a
  exact forkTen z (.inr W) (.inl rfl) g a

end Ten04
