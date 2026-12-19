import Plus.CubicBoth
open Poly Junction Peel
namespace Three
set_option maxHeartbeats 2400000
variable {a b u v A R : Rat} {p : Nat}

/-- The outward rays meet the bottom, right and left sides. Reflect a
top exit through the antidiagonal before applying this lemma. -/
structure Left (a b u v A : Rat) : Prop where
  width : 0<a
  height : 0<b
  inside : 0<u
  exitSide : u+v≤b
  rectangle : (a-u)*v=A
  trapezoid : u*v+u^2/2=A
  total : a*b=3*A

theorem short (f : Left a b u v A) : a≤b := by
  have w := f.rectangle
  have t := f.trapezoid
  have h := f.total
  have y := Rat.div_mul_cancel (a:=u^2) (show (2:Rat)≠0 by decide)
  have g : a*(b-v)=u*(u+v) := by grind
  have k := f.exitSide
  have r := Rat.mul_nonneg (show 0≤b-v-u by grind) (show 0≤a by have := f.width;grind)
  by_cases hl : a≤b
  · exact hl
  have s := Rat.mul_pos f.inside (show 0<a-(u+v) by grind)
  grind

theorem eliminate (f : Left a b u v A) (hi : R<1) (k : R*b=a ∨ R*a=b) :
    Cubic R (u/a) := by
  have w := f.rectangle
  have t := f.trapezoid
  have h := f.total
  have y := Rat.div_mul_cancel (a:=u^2) (show (2:Rat)≠0 by decide)
  have r := Rat.div_mul_cancel (a:=u) (show a≠0 by have := f.width;grind)
  have j : 3*u^2*(a-u)=2*a*b*(a-2*u) := by
    have g : 3*u^2=2*a*b-6*u*v := by grind
    have e : 3*v*(a-u)=a*b := by grind
    calc
      _ = (2*a*b-6*u*v)*(a-u) := by rw [←g]
      _ = 2*a*b*(a-u)-2*u*(3*v*(a-u)) := by grind
      _ = _ := by rw [e];grind
  have z : R*b=a := by
    rcases k with q|q
    · exact q
    have s := short f
    have l := Rat.mul_pos (show 0<1-R by grind) f.width
    grind
  unfold Cubic
  apply canc f.height
  apply canc f.width
  apply canc f.width
  apply canc f.width
  generalize hu : u/a=x at r ⊢
  rw [←r] at j
  grind

theorem noJunction (hp : IsPrime p) (lo : 11≤p) (f : Left a b u v A)
    (arm : R=first (p/3) p ∨ R=second (p/3) p)
    (k : R*b=a ∨ R*a=b) : False := by
  have t := fits (counts hp lo)
  have hi : R<1 := by rcases arm with rfl|rfl;exact t.1.2;exact t.2.2
  have e := eliminate f hi k
  have g := obstruction hp lo (u/a)
  rcases arm with rfl|rfl
  · exact g.1 e
  exact g.2 e

theorem noTriangle (hp : IsPrime p) (lo : 11≤p) (d : Rat) (pos : 0<d) :
    (p:Rat)*d^2≠6 := by
  intro e
  obtain ⟨j,k,z,w,t⟩ := squareDen (x:=d) (k:=p) (i:=6) (by grind)
    (by simpa using e)
  have l := primeFree hp k w
  rw [show k=1 by omega] at t
  simp at t
  rw [t] at e
  have u : p*j^2=6 := Rat.natCast_inj.mp (by
    simp only [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat];exact e)
  have a := Nat.le_of_dvd (show 0<6 by decide) (show p ∣ 6 from ⟨_,u.symm⟩)
  omega
#print axioms noJunction
#print axioms noTriangle
end Three
