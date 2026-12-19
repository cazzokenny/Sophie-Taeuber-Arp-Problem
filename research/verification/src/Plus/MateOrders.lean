import Plus.MateClass
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
open Cut20
open Join20
namespace Mate20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}

variable {N : Nat} {top : Bool} {d : Box}

variable {l : List Box} {P : Nat} {A B E₀ : Rat} {F₁ G₁ : Int → Rat}


/-- Units of the local ring, expressed without extending the valuation to zero. -/
def levelZero (P : Nat) (x : Rat) := O P x ∧ ¬tiny P x
def levelPair (P : Nat) (x y : Rat) :=
  levelZero P (x*(P:Rat)⁻¹) ∧ levelZero P ((P:Rat)*y)

theorem otherIntegral (l : Large P) (i : O P (A*B)) (w : ¬tiny P A) : O P B := by
  have z : A≠0 := fun e => w (e.symm ▸ tiny.zero _)
  apply ((l.integralInv w).mul i).change
  rw [←Rat.mul_assoc,Rat.inv_mul_cancel _ z,Rat.one_mul]

theorem unitOther (l : Large P) (i : levelZero P (A*B)) (h : levelZero P A) :
    levelZero P B :=
  ⟨otherIntegral l i.1 h.2,fun t => i.2 (t.scale h.1)⟩

theorem raiseOrder (l : Large P) (i : levelZero P (A*B)) (h : tiny P A)
    (k : ¬tiny P (A*(P:Rat)⁻¹)) : levelPair P A B := by
  have v : levelZero P (A*(P:Rat)⁻¹) := by
    obtain ⟨w,u,e⟩ := h
    exact ⟨u.change (by rw [e,Rat.mul_comm (P:Rat),Rat.mul_assoc,Rat.mul_inv_cancel _ l.ne,
      Rat.mul_one]),k⟩
  refine ⟨v,unitOther l ?_ v⟩
  rw [show A*(P:Rat)⁻¹*(P*B)=A*B by
    rw [Rat.mul_assoc,←Rat.mul_assoc (P:Rat)⁻¹,Rat.inv_mul_cancel _ l.ne,Rat.one_mul]]
  exact i

def X (s : Int) (q : Box) := spanR s (q.b-q.a)
def Z (s : Int) (q : Box) := spanR s (q.f-q.e)

def Choices (p : Nat) (s : Int) (ps : List Box) :=
  (∀ q∈center ps,levelPair (p+2) (X s q) (Z s q)) ∨
  (∀ q∈center ps,levelPair (p+2) (Z s q) (X s q)) ∨
  (∀ q∈center ps,levelZero (p+2) (X s q) ∧ levelZero (p+2) (Z s q))

variable (H : Frame p N s k t ps C D)
include H

theorem chargedUnit (m : q∈center ps) : levelZero (p+2) (X s q*Z s q) := by
  have v := fullPrice H m
  rw [scaledProduct,Rat.mul_assoc] at v
  have i := v.mod (O.natural _ _)
  have j := Rect.less H.twin H.size (show p<p+2 by omega)
  refine ⟨otherIntegral (qLarge H) i (notTiny (qLarge H) (Rat.natCast_pos.mpr H.size) j),?_⟩
  intro h
  have r : tiny (p+2) (worth q:Rat) := ((h.scale (O.natural _ p)).sub v).change (by unfold X Z;grind)
  have := (qLarge H).lower
  apply Junction.nondiv _ _ r.divides <;> unfold worth <;> split <;> omega

theorem frameOrder :
    ¬tiny (p+2) (spanR (s*(↑(p+2:Nat):Int)) (s+k)) := by
  intro u
  have h : (p:Rat)*spanR (s*(↑(p+2:Nat):Int)) (s+k)=1 := by
    have r : (p:Int)*(s+k)=s*(↑(p+2:Nat):Int) := by
      rw [Int.mul_add,H.thick,Int.natCast_add];grind
    have j := Rat.intCast_inj.mpr r
    rw [Rat.intCast_mul,Rat.intCast_natCast] at j
    have z := Rat.intCast_pos.mpr (Int.mul_pos H.grid.side (show 0<(↑(p+2:Nat):Int) by omega))
    rw [spanR,←Rat.mul_assoc,j,Rat.mul_inv_cancel _ (by grind)]
  exact (qLarge H).one ((u.scale (O.natural _ _)).change h)

theorem finer (x : Int) :
    spanR (s*(↑(p+2:Nat):Int)) x=spanR s x*((↑(p+2:Nat)):Rat)⁻¹ := by
  have v := Rat.intCast_pos.mpr H.grid.side
  rw [spanR,spanR,Rat.intCast_mul,Rat.intCast_natCast,
      Rect.invert (by grind) (qLarge H).ne,Rat.mul_assoc]

/-- Section 15. These are global alternatives, including the completed corners.
The unit case is not asserted to occur. -/
theorem threeOrders : Choices p s ps := by
  have j : 0<(↑(p+2:Nat):Int) := by omega
  by_cases x : ∃ d∈center ps,tiny (p+2) (X s d)
  · obtain ⟨d,m,r⟩ := x
    have v := (horizontalSpans H (a:=1) (by decide) m (by rw [Int.mul_one];exact r)).2
    rw [Int.mul_one] at v
    left
    intro q n
    refine raiseOrder (qLarge H) (chargedUnit H n) (v _ n) (fun e => frameOrder H ?_)
    exact (horizontalSpans H j n (by rw [finer H];exact e)).1
  right
  by_cases z : ∃ d∈center ps,tiny (p+2) (Z s d)
  · obtain ⟨d,m,r⟩ := z
    have v := (verticalSpans H (a:=1) (by decide) m (by rw [Int.mul_one];exact r)).2
    rw [Int.mul_one] at v
    left
    intro q n
    refine raiseOrder (qLarge H) (by rw [Rat.mul_comm];exact chargedUnit H n) (v _ n)
      (fun e => frameOrder H ?_)
    exact (verticalSpans H j n (by rw [finer H];exact e)).1
  right
  intro q n
  have i := chargedUnit H n
  have a : ¬tiny (p+2) (X s q) := fun t => x ⟨_,n,t⟩
  have b : ¬tiny (p+2) (Z s q) := fun t => z ⟨_,n,t⟩
  exact ⟨⟨otherIntegral (qLarge H) (by rw [Rat.mul_comm];exact i.1) b,a⟩,
    ⟨otherIntegral (qLarge H) i.1 a,b⟩⟩


/-- A full internal seam excludes the last alternative. -/
theorem seamNotUnits (v : seam ps) :
    ¬(∀ q∈center ps,levelZero (p+2) (X s q) ∧ levelZero (p+2) (Z s q)) := by
  intro f
  have m := (fixedPair H).1
  rcases seamPole H v m with i|i
  · exact (f _ m).1.2 i
  exact (f _ m).2.2 i

omit H in
theorem ordersReversed (p : Nat) (s : Int) (ps : List Box) :
    Choices p s ps.reverse ↔ Choices p s ps := by
  have h : center ps.reverse=(center ps).reverse := List.filter_reverse
  simp only [Choices,h,List.mem_reverse]

omit H in
/-- Unnumbered statement from Study 20, sections 15–16. No seam, prescribed
positions, or choice of order of the two exceptional tiles is assumed. -/
theorem sectionFifteen (hp : IsPrime p) (hq : IsPrime (p+2)) (lp : 11≤p)
    (g : EqualGrid s p ps) (e : exceptions ps=[C,D])
    (a : Poly.sides C=5) (b : Poly.sides D=5)
    (i : Two20.Axis) (x : parallel i C) (y : parallel i D)
    (v : imbalance s C=2/(p:Rat)) :
    Choices p s (ps.map (orient i)) := by
  obtain ⟨w,z⟩ := orientGrid i g e
  have a1 := (orientSides i C).trans a
  have b1 := (orientSides i D).trans b
  have v1 := (orientBalance i s C).trans v
  rcases opposed w z x y with h|h
  · obtain ⟨_,_,T⟩ := atEquality hp hq lp w z a1 b1 h v1
    exact threeOrders T
  obtain ⟨r,t⟩ := reverseGrid w z
  obtain ⟨_,_,T⟩ := atEquality hp hq lp r t b1 a1 h ((sameBalance w z).trans v1)
  exact (ordersReversed _ _ _).mp (threeOrders T)
end Mate20
