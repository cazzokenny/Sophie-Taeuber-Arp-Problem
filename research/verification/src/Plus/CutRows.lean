import Plus.CutCore
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point
open Two20 hiding high
namespace Cut20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}


structure Filled (s y L R : Int) (F : Int → Int) : Prop extends Line s y F where
  side : 0<s
  lo : -s≤y
  hi : y≤s
  left : 0≤L
  right : 0≤R
  room : L+R≤s
  rise : ∀ x,firstX s y≤x → x<lastX s y →
    (x<firstX s y+L ∨ lastX s y-R≤x) → F (x+1)=F x+1

theorem occupiedU (B : Bands p s k ps C D L R) (a : -s≤y) (b : y<s) :
    Filled s y L R (U ps s y) := by
  refine ⟨(lines B.toData a (by omega)).1,B.g.side,a,by omega,B.left,B.right,B.widths,?_⟩
  intro i v w c
  unfold firstX lastX at *
  rw [(Path20.next (show -s≤i by omega) ps y).1,full B (by simp only [Box.has,hex,above];omega)
    (by simp only [above];omega)]

theorem occupiedV (B : Bands p s k ps C D L R) (a : -s<y) (b : y≤s) :
    Filled s y L R (V ps s y) := by
  refine ⟨(lines B.toData (by omega) b).2,B.g.side,by omega,b,B.left,B.right,B.widths,?_⟩
  intro i v w c
  unfold firstX lastX at *
  rw [(Path20.next (show -s≤i by omega) ps y).2,full B (by simp only [Box.has,hex,below];omega)
    (by simp only [below];omega)]

namespace Filled
variable (f : Filled s y L R F)
include f

theorem ends : -s≤firstX s y ∧ firstX s y≤firstX s y+L ∧
    firstX s y+L≤lastX s y-R ∧ lastX s y-R≤lastX s y ∧ lastX s y≤s := by
  have := f.left;have := f.right;have := f.room;have := f.lo;have := f.hi
  unfold firstX lastX;omega

theorem startRun (a : firstX s y≤x) (b : x≤firstX s y+L) :
    F x=x-firstX s y := by
  have := f.ends
  have j := span (f:=fun n => F n-n) a (by
    intro i u v;dsimp only
    have := f.rise i u (by omega) (.inl (by omega));omega)
  dsimp only at j;have := f.initial;omega

theorem endRun (a : lastX s y-R≤x) (b : x≤lastX s y) :
    F x=F s-(lastX s y-x) := by
  have := f.ends
  have j := span (f:=fun n => F n-n) b (by
    intro i u v;dsimp only
    have := f.rise i (by omega) v (.inr (by omega));omega)
  dsimp only at j;have := f.final;omega

theorem gates : F (firstX s y+L)=L ∧ F (lastX s y-R)=F s-R := by
  have := f.ends
  have a := f.startRun (x:=firstX s y+L) (by omega) (by omega)
  have b := f.endRun (x:=lastX s y-R) (by omega) (by omega)
  omega

theorem saturated (d : F s=L+R) (a : firstX s y≤x) (b : x≤lastX s y) :
    F x=min (x-firstX s y) L+max 0 (x-(lastX s y-R)) := by
  have := f.ends
  by_cases o : x≤firstX s y+L
  · have := f.startRun a o;omega
  by_cases z : lastX s y-R≤x
  · have := f.endRun z b;omega
  have := f.gates
  have := f.slope (a:=firstX s y+L) (b:=x) (by omega) (by omega) (by omega)
  have := f.slope (a:=x) (b:=lastX s y-R) (by omega) (by omega) (by omega)
  omega

theorem centralSlot (h : Slot s F i x) (l : L≤i) (r : i<F s-R) :
    firstX s y+L≤x ∧ x<lastX s y-R := by
  have := f.ends;have := f.gates
  obtain ⟨a,b,c,d⟩ := h
  by_cases v : x<firstX s y+L
  · have := f.slope (a:=x+1) (b:=firstX s y+L) (by omega) (by omega) (by omega);omega
  by_cases w : lastX s y-R≤x
  · have := f.slope (by omega) w (by omega);omega
  omega

end Filled
end Cut20
