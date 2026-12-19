import Plus.PassLimits
open Poly Poly.Edge Contact Fork
open Two20
open Rail20
namespace Path20
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w : Int} {ps : List Box} {q C D : Box}


theorem normalize (l : Large p) (g : EqualGrid s p ps) (e : exceptions ps=[C,D])
    (u : unpaired s C D .y) :
    Data p s (lengthDiff C) ps C D ∧
    (p:Rat)*imbalance s C*s=(((p:Int)*lengthDiff C:Int):Rat) := by
  have f := capsFrom l g e u
  have v := Rat.intCast_pos.mpr g.side
  have a := Rat.mul_inv_cancel (s:Rat) (by grind)
  refine ⟨⟨l,g,e,f⟩,?_⟩
  rw [(capValue g e f).1,Rat.intCast_mul,Rat.intCast_natCast]
  calc
    _ = (p:Rat)*(lengthDiff C:Rat)*((s:Rat)*(s:Rat)⁻¹) := by grind
    _ = _ := by rw [a];grind

/-- Theorem B, residue one. The bound and the full equality conclusion
use only the grid assumptions and the two opposed point supports. -/
theorem theoremB_one (hp : IsPrime p) (lp : 7≤p) (g : EqualGrid s p ps)
    (e : exceptions ps=[C,D]) (u : unpaired s C D .y) (h : (p:Int)=3*m+1) :
    ¬O p (imbalance s C) ∧ O p (p*imbalance s C) ∧ ¬tiny p (p*imbalance s C) ∧
    1≤(p:Rat)*imbalance s C ∧
    ((p:Rat)*imbalance s C=1 → Layout s (lengthDiff C) m p ps C D) := by
  obtain ⟨H,j⟩ := normalize ⟨hp,lp⟩ g e u
  obtain ⟨a,b,c⟩ := orderOne hp lp g e u
  obtain ⟨v,w⟩ := firstResidue H h
  have o := Rat.intCast_pos.mpr g.side
  have z := Rat.intCast_le_intCast.mpr v
  refine ⟨a,b,c,Rat.le_of_mul_le_mul_right (by rw [j];grind) o,fun r => w ?_⟩
  apply Rat.intCast_inj.mp;rw [←j,r];grind

/-- A strict failure of the proposed real bound can only come from
insertion first, with both levels strictly on opposite sides of 0.
The two rank intervals must be equal or touch at one end. -/
theorem testFailure (hp : IsPrime p) (lp : 7≤p) (g : EqualGrid s p ps)
    (e : exceptions ps=[C,D]) (u : unpaired s C D .y)
    (h : (p:Int)=3*m+r) (v : r=1 ∨ r=2) (small : (p:Rat)*imbalance s C<(r:Rat)) :
    r=2 ∧ InsertCase s (lengthDiff C) p ps C D ∧ C.d<0 ∧ 0<D.c ∧
      s<D.c-C.d ∧ s<(p:Int)*lengthDiff C := by
  obtain ⟨H,j⟩ := normalize ⟨hp,lp⟩ g e u
  apply strictFailure H h v
  apply Rat.intCast_lt_intCast.mp
  rw [←j,Rat.intCast_mul]
  exact Rat.mul_lt_mul_of_pos_right small (Rat.intCast_pos.mpr g.side)

/-- Equal displacement of surviving exterior labels does not by itself
give equality of the inserted and deleted intervals. Here the inserted
ranks are [3,5) and the deleted ranks are [1,3). This example concerns
ordered intervals only and asserts no realization by a tiling. -/
theorem adjacentExample :
    (∀ i : Int,0≤i → i<11 → (skip 2 3 i<1 ∨ 3≤skip 2 3 i) →
      (if skip 2 3 i<1 then skip 2 3 i else skip 2 3 i-2)=i) ∧
    (∃ i : Int,0≤i ∧ i<11 ∧ 1≤skip 2 3 i ∧ skip 2 3 i<3) ∧ (1:Int)≠3 := by
  refine ⟨?_,⟨1,by decide⟩,by decide⟩
  intro i _ _ v;unfold skip at *;split at v <;> grind

variable (H : Data p s k ps C D)
include H

/-- If the deleted ranks are immediately left of the inserted ones,
the gaps to the two indicated exterior rays are strictly wider than k.
The weak inequalities come from order and one-sided travel. Equality
would make the common width regular at p. -/
theorem adjacentBounds (d : C.d<D.c) (a : high ps s C.d C.a=t)
    (b : low ps s D.c (D.b-k)=t+k) :
    C.a+k<t ∧ t-s+k<D.b-k := by
  have h := bounds H;have u := H.cap.pos;have r := H.g.side
  obtain ⟨o,v,_⟩ := regular H
  obtain ⟨f,g⟩ := thresholds H (by omega)
  obtain ⟨c,w⟩ := nearTop H (a:=D.c) (by omega) (by omega) (by omega) (by omega) v
  obtain ⟨e,l⟩ := nearBase H (a:=C.d) (by omega) (by omega) (by omega) (by omega) o
  obtain ⟨_,j⟩ := between H (by omega) d (by omega) (by intro n i j;omega) o v
  have s1 := f.bounds;have s2 := g.bounds
  have y : C.a+k≤t ∧ Reg p s (D.b-k-t) := by
    obtain ⟨x,xx⟩ := f.small.existsSlot (i:=t) (by omega) (by omega) r
    have i := f.survives xx
    rw [skip,if_neg (by omega)] at i
    obtain ⟨x1,z,m,n,_,_,q⟩ := j (t+k) (by omega) (by omega)
    have X := f.big.unique m i
    have Z := g.big.unique n (g.removed (by omega) (by omega))
    have vt := l _ _ xx
    have u : C.a+k≤x := by
      by_cases o : x<C.a+k
      · have r1 := f.big.slope (a:=x+1) (b:=C.a+k) (by have := i.lo;omega) (by omega) f.right
        have r2 := f.big.slope f.left (b:=C.a+k) (by omega) f.right
        have := i.after;omega
      omega
    refine ⟨by omega,?_⟩
    rw [show D.b-k-t=z-x1+(x-t) by omega]
    exact add q vt.2.2
  have z : t-s+k≤D.b-k ∧ Reg p s (t-C.a) := by
    obtain ⟨x,xx⟩ := g.small.existsSlot (i:=t+k-1) (by omega) (by omega) r
    have i := g.survives xx
    rw [skip,if_pos (by omega)] at i
    obtain ⟨x1,z,m,n,_,_,q⟩ := j (t+k-1) (by omega) (by omega)
    have Z := g.big.unique n i
    have X := f.big.unique m (f.removed (by omega) (by omega))
    have vt := w _ _ xx
    have u : x<D.b-k := by
      by_cases o : D.b-k≤x
      · have := g.big.slope g.left o (by have := i.hi;omega)
        have := i.before;omega
      omega
    refine ⟨by omega,?_⟩
    rw [show t-C.a=(t+k-1-x)+(z-x1) by omega]
    exact add vt.2.2 q
  have v1 : t-C.a≠k := by intro h;apply pole H;rw [←h];exact z.2
  have v2 : D.b-k-t+s≠k := by
    intro h;have q := add y.2 (regularSides p s r).2.1;rw [h] at q;exact pole H q
  omega

omit H in
theorem widthLimit (p0 : 11≤p) (h : 0<s) (c : 0<k) (a : s≤2*u)
    (b : (p:Int)*k*u=s^2) : 5*k<2*u := by
  have v := Int.mul_le_mul_of_nonneg_right (show (11:Int)≤p by omega)
    (Int.le_of_lt (Int.mul_pos c (show 0<u by omega)))
  have w := Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt h)
  have y := Int.mul_le_mul_of_nonneg_right a (show 0≤2*u by omega)
  apply Int.lt_of_mul_lt_mul_right _ (show 0≤u by omega)
  have := Int.mul_pos c (show 0<u by omega)
  grind

omit H in
/-- A single parallelogram meeting both cap intervals in positive
length would need more area than a tile. Its coordinate width w
would exceed u-k, and its height z would be at least 2u. -/
theorem separateEnds (p0 : 11≤p) (h : 0<s) (c : 0<k) (a : s≤2*u)
    (b : (p:Int)*k*u=s^2) (v : u-k<w) (y : 2*u≤z) :
    3*s^2<(p:Int)*w*z := by
  have f := widthLimit p0 h c a b
  have i := Int.mul_lt_mul_of_pos_right (show 3*k<2*w by omega) (show 0<u by omega)
  have j := Int.mul_le_mul_of_nonneg_left y (show 0≤w by omega)
  have r := Int.mul_lt_mul_of_pos_left (show 3*k*u<w*z by grind)
    (show 0<(p:Int) by omega)
  grind

omit H in
/-- At most two whole tiles fit in the two extra path families.
If there are two, the middle separation is exactly one side. -/
theorem bandLimit (hp : 0<p) (_h : 0<s) (c : 0<k) (a : s≤2*u)
    (b : (p:Int)*k*u=s^2) (d : 6*s^2≤(p:Int)*k*(2*s+2*u)) :
    2*u=s ∧ 6*s^2=(p:Int)*k*(2*s+2*u) := by
  have y := Int.mul_pos (show 0<(p:Int) by omega) c
  have i := Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt y)
  have e1 : (p:Int)*k*(2*u)=2*s^2 := by grind
  have e2 : (p:Int)*k*(2*s+2*u)=2*((p:Int)*k*s)+2*s^2 := by grind
  have v : (p:Int)*k*(2*u)=(p:Int)*k*s := by omega
  have m := Int.eq_of_mul_eq_mul_left (show (p:Int)*k≠0 by omega) v
  exact ⟨m,by omega⟩
end Path20
