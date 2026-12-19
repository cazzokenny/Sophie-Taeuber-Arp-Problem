import Plus.CutInsert
import Plus.CutUpper
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
namespace Cut20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}


theorem integerGap (a : 0<s) (b : 0<t) (c : 2*t<s) (h : (p:Int)*k=2*s)
    (q : (p:Int)*(s*s-k*t)=3*n*s^2) : False := by
  have v : ((p:Int)-3*n)*s=2*t := by
    apply Int.eq_of_mul_eq_mul_right (show s≠0 by omega)
    have i := congrArg (fun y : Int => y*t) h
    dsimp only at i;grind
  by_cases u : (p:Int)-3*n≤0
  · have := Int.mul_le_mul_of_nonneg_right u (Int.le_of_lt a);omega
  have := Int.mul_le_mul_of_nonneg_right (show 1≤(p:Int)-3*n by omega) (Int.le_of_lt a);omega

theorem splitZero (B : Bands p s k ps C D L R) (a : D.c<0) (b : 0<C.d) (e : L+R+k=s)
    (m : q∈ps) (v : moves q) : q.d≤0 ∨ 0≤q.c := by
  by_cases h : q.d≤0 ∨ 0≤q.c
  · exact h
  have i := B.g.side
  have j := oneBound B m v (crossing B m v (by omega) (by omega)) (y:=0) (by omega) (by omega)
  rw [rowCount B.toData (by omega) (by omega),if_neg (by omega),if_pos (by omega),
    fee,strip,if_pos (by omega)] at j
  have := (moverArea B.toData m v).1;omega

variable (H : Data p s k ps C D)
include H

theorem upperSlots (a : D.c<0) (b : 0<C.d) :
    acc 0 s (fun y => U ps s y s)=s*s-k*C.d := by
  have := bounds H;have := H.g.side
  have i : acc 0 s (fun y => U ps s y s)=acc 0 s (fun y => s-strip 0 C.d k y) := by
    apply accEq
    intro y c d
    rw [rowCount H (by omega) d];unfold strip;grind
  rw [i,accSub _ _ (fun _ => s) (strip 0 C.d k),accConst (by omega),
    stripSum (by omega) (by omega) (by omega),Int.sub_zero,Int.sub_zero]

/-- In the mixed case the equator separates all moving tiles. Counting
the upper half would put an integer strictly between zero and one. -/
theorem excludeMixed (h : (p:Int)*k=2*s) (f : StrictCaps C D k)
    (g : SideCase s k ps C D) : False := by
  obtain ⟨i,j,z⟩ := g
  have := H.g.side;have := H.cap.pos;have := H.cap.top;have := H.cap.bottom
  have B := removalBands H (by omega) rfl j.symm
  have y := innerCaps B
  unfold inner at y;unfold StrictCaps at f;unfold dx dz at z
  have a : D.c<0 := by omega
  have b : 0<C.d := by omega
  obtain ⟨n,w⟩ := upperIntegral H (fun _ m v => splitZero B a b (by omega) m v)
  rw [upperSlots H a b] at w
  exact integerGap H.g.side b (by omega) h w
end Cut20
