import Plus.HermitianGap
open Poly
open Std Lean.Grind
namespace Shape24
set_option maxHeartbeats 2500000
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
attribute [local instance] Semiring.natCast Ring.intCast
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
variable {h k l : H K} {a b c d e f : K}

def integral (w : H K) := zi w.s ∧ zi w.t ∧ zi w.u ∧ zi w.v
theorem scaledGap {w : H K} {g : K} (p : h.Pos) (q : k.Pos) (t : h.det=k.det)
    (b : ¬Rel h k) (r : g≠0) (a : delta h k=scale g w) (e : integral w) :
    2*g^2≤gap h k := by
  have n : h≠k := by intro z;subst k;exact b (Rel.refl h)
  have x := positiveGap p q t n
  rw [scaleGap a] at x ⊢
  have i : 0< -w.det := by
    by_cases i : 0< -w.det
    · exact i
    have := OrderedRing.mul_le_mul_of_nonneg_left (show -w.det≤0 by grind) (OrderedRing.sq_nonneg (a:=g))
    grind
  obtain ⟨u,v,s,l⟩ := e
  have j : zi (-w.det-1) := by
    rw [show -w.det-1= -(w.s*w.t-w.u*w.u-w.v*w.v)-1 by unfold H.det;grind]
    exact (((u.mul v).sub (s.mul s)).sub (l.mul l)).neg.sub z1
  have z : -w.det≠1 := fun y => b (gapOne r t a u v s l y)
  have := spl j
  have := OrderedRing.mul_le_mul_of_nonneg_left (show 2≤ -w.det by grind) (OrderedRing.sq_nonneg (a:=g))
  grind

theorem parity (i : Int) : i^2%2=i%2 := by
  rw [show i^2=i*i by grind,Int.mul_emod]
  rcases (show i%2=0 ∨ i%2=1 by omega) with a|a <;> rw [a] <;> decide
theorem parityArea (p : Box) : (Poly.L p+Poly.R p)%2=p.area%2 := by
  have a : p.area=2*(X p*Y p)-(Poly.L p)^2-(Poly.R p)^2 := by
    unfold X Y Poly.L Poly.R Box.area;grind
  rw [a];have := parity (Poly.L p);have := parity (Poly.R p);omega

theorem integralDiff {p q : Box} (t : p.area=q.area) : integral (delta (grid p) (grid q)) := by
  have i := parityArea p;have j := parityArea q
  let m := (Poly.L p+Poly.R p-Poly.L q-Poly.R q)/2
  let n := (Poly.L p-Poly.R p-Poly.L q+Poly.R q)/2
  have a : 2*m=Poly.L p+Poly.R p-Poly.L q-Poly.R q := by unfold m;omega
  have b : 2*n=Poly.L p-Poly.R p-Poly.L q+Poly.R q := by unfold n;omega
  have c := congrArg (fun x : Int => (x:Rat)) a
  have d := congrArg (fun x : Int => (x:Rat)) b
  refine ⟨⟨X p-X q,?_⟩,⟨Y p-Y q,?_⟩,⟨m,?_⟩,⟨n,?_⟩⟩ <;>
    simp only [grid,delta,Rat.intCast_sub,Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat] at c d ⊢ <;> grind

theorem gridGap {p q : Box} (a : p.ok) (b : q.ok) (e : 0<p.area)
    (t : p.area=q.area) (n : ¬Poly.Cong p q) : 2≤gap (grid p) (grid q) := by
  have f : 0<q.area := by omega
  have u : (grid p).det=(grid q).det := by
    have := measurements p;have := measurements q;grind
  have y : ¬Rel (grid p) (grid q) := fun v => n ((gridClassification a b e f).mpr v)
  have r : delta (grid p) (grid q)=scale 1 (delta (grid p) (grid q)) := by
    simp only [scale,delta,H.mk.injEq];grind
  have := scaledGap (valid a e).1 (valid b f).1 u y (by decide) r (integralDiff t)
  grind

theorem sharp : ∃ p q : Box,p.ok ∧ q.ok ∧ 0<p.area ∧ p.area=q.area ∧
    ¬Poly.Cong p q ∧ gap (grid p) (grid q)=2 := by
  refine ⟨⟨0,5,0,7,3,11⟩,⟨0,4,0,8,2,12⟩,by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  intro a
  exact (by decide : (Box.mk 0 5 0 7 3 11).spectrum≠(Box.mk 0 4 0 8 2 12).spectrum) a.eqKey
#print axioms gridGap
#print axioms sharp
end Shape24
