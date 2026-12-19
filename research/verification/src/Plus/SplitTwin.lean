import Plus.SplitParity
import Plus.RectUnit
open Contact Rect
namespace Split20
set_option maxHeartbeats 2500000
variable {x y z a b c S t w h : Rat} {xs ys : List Box} {n m : Nat}
open Two20
variable {p q k : Nat}

theorem amountUnit (r : p=3*m+2) (l : 3≤m) (hq : Poly.IsPrime (p+2)) :
    O (p+2) (amount p) ∧ O (p+2) (amount p)⁻¹ := by
  have t := Rat.natCast_pos.mpr (show 0<p by omega)
  unfold amount
  rw [Rect.invert (by decide) (by grind)]
  exact ⟨(show O (p+2) 3 by simpa using O.natural (p+2) 3).mul (O.natural _ _),
    (show O (p+2) (3:Rat)⁻¹ by simpa using Rect.less hq (i:=3) (by omega) (by omega)).mul
      (Rect.less hq (by omega) (by omega))⟩

/-- The d-tile remainder has area 3pd+2 in this scaling. Its
residue modulo q=p+2 is -2(3d-1), with 0<3d-1<q. -/
theorem remainderUnit (r : p=3*m+2) (l : 3≤m) (hq : Poly.IsPrime (p+2))
    (a : 0<n) (b : n≤m) : O (p+2) ((n:Rat)*amount p+2)⁻¹ := by
  have u : Large (p+2) := ⟨hq,by omega⟩
  apply u.integralInv
  intro t
  have d := (tiny.of (O.natural (p+2) (3*n))).sub t
  have f := d.mul (Rect.less hq (i:=2) (by omega) (by omega))
  have v : ((3*n-1:Nat):Rat)+1=3*n := by
    have z := Rat.natCast_inj.mpr (show 3*n-1+1=3*n by omega)
    simpa only [Rat.natCast_mul,Rat.natCast_add,show ((3:Nat):Rat)=3 by decide,
      show ((1:Nat):Rat)=1 by decide] using z
  apply Junction.nondiv (show 0<3*n-1 by omega) (show 3*n-1<p+2 by omega)
  apply tiny.divides
  apply f.change
  rw [Rat.natCast_add,Rat.natCast_mul,show ((3:Nat):Rat)=3 by decide,show ((2:Nat):Rat)=2 by decide]
  unfold amount
  have g := Rat.mul_inv_cancel (2:Rat) (by decide)
  apply Peel.canc (by decide : (0:Rat)<2);grind

theorem keepPole (q1 : Large q) (t : ¬O q x) (k : x*y=a) (r : O q a) : tiny q y :=
  ((q1.smallInv t).scale r).change (by
    rw [←k,Rat.mul_comm x y,Rat.mul_assoc,Rat.mul_inv_cancel _ (Fork.nz t),Rat.mul_one])

theorem keepTiny (q1 : Large q) (t : tiny q x) (k : x*y=a) (r : O q a⁻¹) (l : 0<a) :
    ¬O q y := by
  intro v;exact incompatible (by have := q1.lower;omega) l ((t.mul v).change k) r

theorem firstPole (r : p=3*m+2) (l : 3≤m) (hq : Poly.IsPrime (p+2))
    (a : 0<n) (b : n≤m) : ¬O (p+2) (width p n) := by
  have u : Large (p+2) := ⟨hq,by omega⟩
  have h : tiny (p+2) (side p) := (tiny.of (Rect.one (p+2))).change (by
    rw [Rat.mul_one,Rat.natCast_add];simp [side])
  have g := Rat.mul_pos (Rat.natCast_pos.mpr a) (scales r l).1
  exact keepTiny u h (by rw [Rat.mul_comm,weightEq]) (remainderUnit r l hq a b) (by grind)

theorem Column.orient (r : p=3*m+2) (l : 3≤m) (hq : Poly.IsPrime (p+2))
    (g : Column (amount p) 2 n x y xs) (s : n≤m) :
    (¬O (p+2) x → ∀ e∈xs,¬O (p+2) e.w ∧ tiny (p+2) e.h) ∧
    (tiny (p+2) x → ∀ e∈xs,tiny (p+2) e.w ∧ ¬O (p+2) e.h) := by
  have u : Large (p+2) := ⟨hq,by omega⟩
  have w := (scales r l).1
  have i := amountUnit r l hq
  have b : O (p+2) 2 := by simpa using O.natural (p+2) 2
  induction g with
  | cap x y h j f =>
    have k := remainderUnit r l hq (n:=1) (by decide) s
    rw [show ((1:Nat):Rat)=1 by decide,Rat.one_mul] at k
    constructor <;> intro t e a <;> have z : e=⟨0,x,0,y⟩ := by simpa using a
    · subst e;simp only [Box.w,Box.h,show x-0=x by grind,show y-0=y by grind]
      exact ⟨t,keepPole u t f (i.1.add b)⟩
    subst e;simp only [Box.w,Box.h,show x-0=x by grind,show y-0=y by grind]
    exact ⟨t,keepTiny u t f k (by grind)⟩
  | @cut x y z n xs h j f tail ih =>
    have d := tail.pos
    have e : x*z=(n:Rat)*amount p+2 := by rw [Rat.mul_comm,tail.product]
    have k := remainderUnit r l hq d.2.2 (by omega)
    have v := Rat.mul_pos (Rat.natCast_pos.mpr d.2.2) w
    obtain ⟨j1,j2⟩ := ih (by omega)
    constructor
    · intro t a c
      rcases List.mem_cons.mp c with rfl|c
      · simp only [Box.w,Box.h,show x-0=x by grind]
        exact ⟨t,keepPole u t f i.1⟩
      obtain ⟨d0,c0,rfl⟩ := List.mem_map.mp c
      exact (j2 (keepPole u t e (((O.natural _ n).mul i.1).add b)) d0 c0).symm
    intro t a c
    rcases List.mem_cons.mp c with rfl|c
    · simp only [Box.w,Box.h,show x-0=x by grind]
      exact ⟨t,keepTiny u t f i.2 w⟩
    obtain ⟨d0,c0,rfl⟩ := List.mem_map.mp c
    exact (j1 (keepTiny u t e k (by grind)) d0 c0).symm
end Split20
