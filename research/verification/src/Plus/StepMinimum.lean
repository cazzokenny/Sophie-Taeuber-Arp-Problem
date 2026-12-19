import Plus.StepNeed
open Poly Peel
namespace Guill05
set_option maxHeartbeats 1400000
variable {p n : Nat} {w r : Rat}

theorem necessity (hp : IsPrime p) (lp : 11≤p) (f : Has p n) : Need p n := by
  obtain ⟨l,w,r,ts,cut,d,rfl⟩ := f
  have u : Outer p w r ts := cut.info hp lp d
  rcases u with ⟨rfl,_⟩|h
  · simp at l
  exact h

theorem lower (hp : IsPrime p) (lp : 11≤p) (f : Has p n) : 3≤n := by
  obtain ⟨_,_,_,_,_,_,_,_⟩ := necessity hp lp f
  omega

theorem threeGaps (hp : IsPrime p) (lp : 11≤p) (f : Has p 3) : Gaps05.Gaps p 1 1 := by
  obtain ⟨i,j,_,_,_,_,_,h⟩ := necessity hp lp f
  rwa [show i=1 by omega,show j=1 by omega] at h

theorem lowerFour (hp : IsPrime p) (lp : 11≤p) (h : ¬Gaps05.Gaps p 1 1) (f : Has p n) :
    4≤n := by
  have a := lower hp lp f
  by_cases e : n=3
  · subst n;exact False.elim (h (threeGaps hp lp f))
  omega

theorem residueFour (hp : IsPrime p) (lp : 11≤p) (h : p%24=7 ∨ p%24=11 ∨ p%24=19)
    (f : Has p n) : 4≤n := by
  apply lowerFour hp lp _ f
  apply Gaps05.noGaps ⟨hp,lp,by decide,by decide,by decide,by decide⟩
  rcases h with h|h|h <;> rw [h] <;> decide

theorem Fits.has (h : Fits p n) : Has p n := by
  obtain ⟨l,w,r,u,_⟩ := h
  exact ⟨l,w,r,u⟩

def Inside (x y : Rat) := -1≤x ∧ x≤1 ∧ -1≤y ∧ y≤1 ∧ -1≤x+y ∧ x+y≤1

def Contained (w r : Rat) :=
  ∃ a b : Rat, ∀ x y : Rat, Trap.Rect w r x y → Inside (x+a) (y+b)

theorem fit (a : 0<w) (b : 0<r) : Contained w r ↔ w+r≤2 := by
  constructor
  · rintro ⟨x,y,h⟩
    have g := h 0 0 (by unfold Trap.Rect;grind)
    have q := h w r (by unfold Trap.Rect;grind)
    unfold Inside at g q;grind
  intro e
  refine ⟨-w/2,-r/2,?_⟩
  intro x y h
  have s := Rat.div_mul_cancel (a:=-w) (by decide : (2:Rat)≠0)
  have t := Rat.div_mul_cancel (a:=-r) (by decide : (2:Rat)≠0)
  unfold Trap.Rect at h;unfold Inside;grind

theorem literalFit (hp : IsPrime p) (lp : 11≤p) :
    Fits p n ↔ 2≤n ∧ ∃ w r, Realizes p n w r ∧ Contained w r := by
  have eq (w r : Rat) (g : Realizes p n w r) : Contained w r ↔ w+r≤2 := by
    obtain ⟨_,c,_⟩ := g
    exact fit (c.measure hp lp).1.1 (c.measure hp lp).1.2
  constructor
  · rintro ⟨u,w,r,g,h⟩;exact ⟨u,w,r,g,(eq w r g).mpr h⟩
  rintro ⟨u,w,r,g,h⟩;exact ⟨u,w,r,g,(eq w r g).mp h⟩

theorem capacity (hp : IsPrime p) (lp : 11≤p) (f : Fits p n) : 3*n≤p := by
  obtain ⟨_,w,r,⟨ts,h,_,rfl⟩,e⟩ := f
  obtain ⟨s,_,eq⟩ := h.measure hp lp
  simp only [Good,Cell.area] at s eq
  have k := Rat.mul_nonneg (show 0≤2-w-r by grind) (show 0≤2+w+r by grind)
  have q : 0≤(w-r)*(w-r) := by
    rcases Rat.le_total (a:=w) (b:=r) with a|a
    · have := Rat.mul_nonneg (show 0≤r-w by grind) (show 0≤r-w by grind);grind
    exact Rat.mul_nonneg (by grind) (by grind)
  have z := Rat.mul_nonneg (Rat.le_of_lt (Rat.natCast_pos.mpr (show 0<p by omega)))
    (show 0≤1-w*r by grind)
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_mul,Rat.natCast_ofNat];grind
end Guill05
