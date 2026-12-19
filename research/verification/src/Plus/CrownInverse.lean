import Plus.CrownSquare
open Std Lean.Grind LinearProof
namespace Perim08
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {K : Type} [Field K]
open Poly.Spectrum
variable (a : Atlas)
abbrev Atlas.Tile := { i // i∈a.net.tiles }
def Atlas.pad (x : a.Tile → K) : Nat → K := fun i =>
  if m : i∈a.net.tiles then x ⟨i,m⟩ else 0

theorem Atlas.support (x : a.Tile → K) : onSet a.net.tiles (a.pad x) :=
  fun _ h => dif_neg h

theorem Atlas.hit (x : a.Tile → K) (i : a.Tile) : a.pad x i.val=x i :=
  dif_pos i.property

theorem Atlas.validSum {u v : Nat → K} (h : a.net.valid u) (j : a.net.valid v)
    (c : K) : a.net.valid (plus u c v) := by
  constructor
  · intro i w;unfold plus;rw [h.1 i w,j.1 i w];grind
  intro b m
  have f := h.2 b m
  have g := j.2 b m
  unfold Node.equation at f g ⊢
  simp only [plus];grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable (m : a.fits K)

noncomputable def Atlas.back (m : a.fits K) (x : a.Tile → K) :=
  a.net.expand (Classical.choose (a.surj m _ (a.support x)))

theorem Atlas.validBack (x : a.Tile → K) : a.net.valid (a.back m x) :=
  a.net.expands _

theorem Atlas.right (x : a.Tile → K) (i : a.Tile) : a.per (a.back m x) i.val=x i := by
  have w := congrFun (Classical.choose_spec (a.surj m _ (a.support x))).2 i.val
  rw [a.hit] at w
  simpa only [system,cut,if_pos i.property,back] using w

theorem Atlas.unique (x : a.Tile → K) {q : Nat → K} (h : a.net.valid q)
    (z : ∀i : a.Tile,a.per q i.val=x i) : q=a.back m x := by
  obtain ⟨hs,hv⟩ := Classical.choose_spec (a.surj m _ (a.support x))
  have k : a.system (cut a.net.free q)=a.pad x := by
    unfold system
    rw [a.net.recover q h]
    funext i
    by_cases e : i∈a.net.tiles
    · exact (if_pos e).trans ((z ⟨i,e⟩).trans (a.hit x ⟨i,e⟩).symm)
    rw [cut_on _ _ i e,a.support x i e]
  have e := a.same m (cut_on _ _) hs (k.trans hv.symm)
  exact (a.net.recover q h).symm.trans (congrArg a.net.expand e)

theorem Atlas.back_lin (x y : a.Tile → K) (c : K) :
    a.back m (plus x c y)=plus (a.back m x) c (a.back m y) := by
  symm
  apply a.unique m _ (a.validSum (a.validBack m x) (a.validBack m y) c)
  intro i
  rw [a.per_lin,a.right,a.right];rfl

theorem Atlas.rational (x : a.Tile → K) (r : ∀i,Coeff true (x i)) :
    ∀j,Coeff true (a.back m x j) := by
  obtain ⟨u,v,w,h⟩ := a.ratSurj m _ (a.support x) (by
    intro i;unfold pad;split;exact r _;exact .zero)
  obtain ⟨s,d⟩ := Classical.choose_spec (a.surj m _ (a.support x))
  unfold back
  rw [←a.same m v s (h.trans d.symm)]
  exact a.net.integral w
end Perim08
