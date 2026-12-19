import Plus.LinkLocal
open Poly Peel Contact Fork
namespace Link
set_option maxHeartbeats 1900000
variable {p q m : Nat} {u r w h t x y : Rat}

structure Sides (p m : Nat) (w h u r t : Rat) : Prop where
  dim : (w=1 ∧ p*h=3*(m:Rat)) ∨ (h=1 ∧ p*w=3*(m:Rat))
  pos : 0<w ∧ 0<h ∧ w≤1 ∧ h≤1
  box : 0<u ∧ 0<r ∧ u+r<w ∧ 0<t ∧ t<2*h
  rays : 2*u≤2*h-t ∧ 2*r≤t
  left : Fee p (u*(u+t))
  right : Fee p (r*(r+(2*h-t)))
  bottom : Fee p (u^2-r^2+w*t)
  top : Fee p (r^2-u^2+w*(2*h-t))

theorem Sides.flip (a : Sides p m w h u r t) : Sides p m w h r u (2*h-t) := by
  have l := a.box;have r0 := a.rays
  refine ⟨a.dim,a.pos,by grind,by grind,a.right,?_,a.top,?_⟩
  all_goals rw [show 2*h-(2*h-t)=t by grind]
  · exact a.left
  · exact a.bottom

theorem Sides.dims (a : Sides p m w h u r t) (hp : IsPrime p) (hq : IsPrime q)
    (n : q≠p) : O q w ∧ O q h := by
  rcases a.dim with ⟨l,f⟩|⟨l,f⟩
  · exact ⟨(oneO _).change l.symm,away hp hq n (i:=3*m)
      (by rw [Rat.natCast_mul,Rat.natCast_ofNat,f])⟩
  · exact ⟨away hp hq n (i:=3*m) (by rw [Rat.natCast_mul,Rat.natCast_ofNat,f]),
      (oneO _).change l.symm⟩

theorem Sides.iff (a : Sides p m w h u r t) (hp : IsPrime p) (hq : IsPrime q)
    (n : q≠p) : ¬O q u ↔ ¬O q r := by
  have d := (a.dims hp hq n).1
  exact ⟨fun e => bothOrNone hq (a.left.softAt hp hq) (a.bottom.softAt hp hq) e d,
    fun e => bothOrNone hq (a.right.softAt hp hq) (a.top.softAt hp hq) e d⟩

theorem Sides.sum (a : Sides p m w h u r t) (hp : IsPrime p) (hq : IsPrime q)
    (n : q≠p) : O q (u+r) := by
  by_cases l : O q u
  · by_cases k : O q r
    · exact l.add k
    exact False.elim (((a.iff hp hq n).mpr k) l)
  have r1 := (a.iff hp hq n).mp l
  have s := cut hq l (a.left.softAt hp hq)
  have b := cut hq r1 (a.right.softAt hp hq)
  exact ((s.add b).sub ((twoO _).mul (a.dims hp hq n).2)).change (by grind)

theorem noTiny (l : 0<x) (g : x<1) (f : ∀ q, IsPrime q → O q x) : False := by
  obtain ⟨k,rfl⟩ := Thin.whole l f
  have := Rat.natCast_pos.mp l
  have t : k<1 := Rat.natCast_lt_natCast.mp (by simpa using g)
  omega

theorem Sides.poles (a : Sides p m w h u r t) (hp : IsPrime p) : ¬O p u ∧ ¬O p r := by
  have d := a.box
  have k := a.pos
  have either : ¬O p (u+r) := by
    intro o
    apply noTiny (show 0<u+r by grind) (by grind)
    intro q g
    by_cases n : q=p
    · subst q;exact o
    exact a.sum hp g n
  have one {u r t : Rat} (b : Sides p m w h u r t) (l : ¬O p u) (j : O p r) : False := by
    have h1 := onePole hp (b.left.softAt hp hp) (b.bottom.softAt hp hp) l j
    have e := b.box
    apply noTiny (show 0<w-(u+r) by grind) (by grind)
    intro q g
    by_cases n : q=p
    · subst q;exact (h1.neg.sub j).change (by grind)
    exact (b.dims hp g n).1.sub (b.sum hp g n)
  by_cases l : O p u
  · exact False.elim (one a.flip (fun z => either (l.add z)) l)
  exact ⟨l,one a l⟩

theorem Sides.long (a : Sides p m w h u r t) (hp : IsPrime p) : w=1 ∧ p*h=3*(m:Rat) ∧
    (u+r+2*h=1 ∨ u+r+2*h=2) := by
  obtain ⟨l,d⟩ := a.poles hp
  have k := a.pos
  have f := a.box
  have z : O p (u+r+2*h) :=
    ((cut hp l (a.left.softAt hp hp)).add (cut hp d (a.right.softAt hp hp))).change (by grind)
  have j := a.dim
  rcases j with ⟨e,g⟩|⟨e,_⟩
  · obtain ⟨n,x⟩ := Thin.whole (show 0<u+r+2*h by grind) (by
      intro q b
      by_cases y : q=p
      · subst q;exact z
      exact (a.sum hp b y).add ((twoO q).mul (a.dims hp b y).2))
    have t1 : 0<n := Rat.natCast_pos.mp (by grind)
    have t2 : n<3 := Rat.natCast_lt_natCast.mp (by rw [Rat.natCast_ofNat];grind)
    refine ⟨e,g,?_⟩
    rcases (show n=1 ∨ n=2 by omega) with b|b <;> rw [b] at x <;> simp at x <;> grind
  · exfalso
    apply noTiny (show 0<u+r by grind) (by grind)
    intro q b
    by_cases y : q=p
    · subst q;exact (z.sub (twoO _)).change (by grind)
    exact a.sum hp b y
end Link
