import Plus.LinkSides
import Plus.ZigPath
open Poly Peel Contact Fork
namespace Link
set_option maxHeartbeats 2100000
variable {p q m : Nat} {u r w h t x y : Rat}

theorem Sides.units (a : Sides p m w h u r t) (hp : IsPrime p)
    (hq : IsPrime q) (n : q≠p) : O q u := by
  by_cases l : O q u
  · exact l
  have f := (a.left.evenPole hp hq n l).add (a.right.evenPole hp hq n ((a.iff hp hq n).mp l))
  have k := hq.1
  have j := Rat.natCast_pos.mpr (show 0<q by omega)
  have e := Rat.mul_inv_cancel (2*(q:Rat)) (by grind)
  have d : ∃ x : Rat, O q x ∧ q*x=1 := by
    rcases (a.long hp).2.2 with v|v
    · refine ⟨_,(twoO q).mul f,?_⟩
      simp only [Rat.div_def];grind
    · refine ⟨_,f,?_⟩
      simp only [Rat.div_def];grind
  obtain ⟨x,g,e1⟩ := d
  have := Nat.eq_one_of_dvd_one (show q∣1 from by
    simpa using g.divides (m:=1) (k:=q) (a:=1) (by simpa) (by simp))
  omega

theorem Sides.length (a : Sides p m w h u r t) (hp : IsPrime p) : u+t=1 := by
  have w := (a.long hp).1
  have b := a.box
  have f := a.rays
  have g := a.pos
  obtain ⟨N,e⟩ := Thin.whole (show 0<u+t by grind) (by
    intro q hq
    by_cases n : q=p
    · subst q;exact cut hp (a.poles hp).1 (a.left.softAt hp hp)
    have l := a.units hp hq n
    have r1 := a.flip.units hp hq n
    have k := a.bottom.localHalf hp hq n
    have t1 := Rat.mul_inv_cancel 2 (show (2:Rat)≠0 by grind)
    exact (l.add ((((twoO _).mul k).add r1.sq).sub l.sq)).change (by rw [Rat.div_def];grind))
  have i : 0<N := Rat.natCast_pos.mp (by grind)
  have j : N<2 := Rat.natCast_lt_natCast.mp (by rw [Rat.natCast_ofNat];grind)
  rw [e,show N=1 by omega];simp

theorem vertical (hp : IsPrime p) (lp : 11≤p) (a : Sides p m w h u r t) : False := by
  have f := a.length hp
  have g := a.flip.length hp
  obtain ⟨_,v,_⟩ := a.long hp
  obtain ⟨l,b⟩ := a.left
  obtain ⟨k,c⟩ := a.right
  rw [f] at b;rw [g] at c
  have T : 2*(p:Rat)=6*(l+k+(m:Rat)) := by
    have j := congrArg (fun x : Rat => p*x) f
    have d := congrArg (fun x : Rat => p*x) g
    dsimp only at j d;grind
  have K : p=3*(l+k+m) := Rat.natCast_inj.mp (by
    simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat];grind)
  exact largeNotSmall hp (by omega) (by omega)

/-- The two straight end segments of the diagonal layout constitute a zigzag
with one diagonal and four positive weights, in unscaled coordinates. -/
theorem diagonal {a b c d : Nat} (hp : IsPrime p) (lp : 11≤p)
    (l : 0<y) (e : y<x) (r : x<1) (v : 0<u) (z : 0<t)
    (s : u+t+x-y≤1)
    (i : 0<a) (j : 0<b) (k : 0<c) (n : 0<d)
    (A : Zig.Step p x x y u a b) (B : Zig.Step p y x y t c d) : False := by
  apply Zig.noPath (x:=fun i => if i=0 then x else y) (V:=fun i => if i=0 then u else t)
    hp lp (n:=1) (by decide)
  constructor
  · intro i h
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> simp <;> grind
  · intro i j h g
    rw [show i=0 by omega,show j=1 by omega];exact e
  · intro i h
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact ⟨a,b,‹0<a›,j,A⟩
    · exact ⟨c,d,k,n,B⟩
  · exact s
#print axioms vertical
#print axioms diagonal
end Link
