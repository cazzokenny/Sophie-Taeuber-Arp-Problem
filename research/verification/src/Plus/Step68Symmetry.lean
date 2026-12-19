import Plus.Step68Column
import Plus.Step68Distinct
namespace Frame68
set_option maxHeartbeats 1600000
def inv (x : Rat) := 1/x
def base (x : Rat) := inv x-inv (1-x)
def F (x y : Rat) := base x+inv (x-y)
def corrections (x y t a b c d : Rat) :=
  F x y=t*(a*(y-1)+c-d*y) ∧ F y x=t*(-a*(x-1)-b+d*x)
variable {x y t a b c d : Rat}
theorem times (u : x≠0) : inv x*x=1 := Rat.div_mul_cancel u

theorem reciprocal (p : 0<x) (q : x<y) : inv y<inv x := by
  have h := times (x:=x) (by grind)
  have k := times (x:=y) (by grind)
  have g : 0<inv y := by
    by_cases j : 0<inv y
    · exact j
    have := Rat.mul_nonneg (show 0≤ -inv y by grind) (show 0≤y by grind)
    grind
  exact Seam68.strict (u:=inv x) p g q (by grind)

theorem decreasing (p : 0<x) (q : x<y) (r : y<1) : base y<base x := by
  have := reciprocal p q
  have := reciprocal (show 0<1-y by grind) (show 1-y<1-x by grind)
  unfold base;grind

theorem cancel (u : x≠y) : F x y+F y x=base x+base y := by
  have q := times (x:=x-y) (by grind)
  have r := times (x:=y-x) (by grind)
  have t : inv (x-y)= -inv (y-x) := by
    calc
      _ = inv (x-y)*(inv (y-x)*(y-x)) := by rw [r];grind
      _ = -(inv (x-y)*(x-y))*inv (y-x) := by grind
      _ = _ := by rw [q];grind
  unfold F;rw [t];grind

theorem reflect (p : 0<x) (q : x<y) (r : y<1) (e : F x y+F y x=0) : x+y=1 := by
  rw [cancel (by grind)] at e
  have s : base (1-y)=base x := by
    unfold base at *
    rw [show 1-(1-y)=y by grind];grind
  by_cases h : x<1-y
  · have := decreasing p h (by grind);grind
  by_cases k : 1-y<x
  · have := decreasing (by grind) k (by grind);grind
  grind

theorem clearF (u : 0<x) (q : x<1) (s : x≠y) :
    F x y * (x*(1-x)*(x-y))=(1-2*x)*(x-y)+x*(1-x) := by
  unfold F base
  calc
    _ = inv x*x*(1-x)*(x-y)-inv (1-x)*(1-x)*x*(x-y)+inv (x-y)*(x-y)*x*(1-x) := by grind
    _ = _ := by rw [times (by grind),times (by grind),times (by grind)];grind

theorem notFive (s : 0≤x) (e : x^2=5) : False := by
  obtain ⟨n,d,p,g,j⟩ := Junction.squareDen (k:=1) (i:=5) s (by rw [e];decide +kernel)
  have t : d=1 := by
    have := Nat.le_of_dvd (by decide : 0<1) g
    rw [Nat.pow_two] at this;have := Nat.mul_le_mul_left d p;omega
  rw [t] at j
  have k : x=(n:Rat) := by simpa using j
  rw [k,←Rat.natCast_pow] at e
  have r : n^2=5 := Rat.natCast_inj.mp (e.trans (by decide +kernel))
  by_cases a : n≤2
  · have := Nat.pow_le_pow_left a 2;omega
  have := Nat.pow_le_pow_left (show 3≤n by omega) 2;omega

theorem nonFlat (p : 0<x) (q : x<y) (r : y<1) (e : x+y=1) : F x y≠0 := by
  intro h
  have k := clearF p (show x<1 by grind) (show x≠y by grind)
  rw [h,show y=1-x by grind] at k
  exact notFive (x:=5*(1-2*x)) (by grind) (by grind)

theorem symmetric (p : 0<x) (q : x<y) (r : y<1) (e : corrections x y t a b c d)
    (h : a=d) (k : b=c) : x+y=1 ∧ a≠b := by
  subst d;subst c
  obtain ⟨l,w⟩ := e
  have u := reflect p q r (by grind)
  refine ⟨u,?_⟩
  intro g;subst b;exact nonFlat p q r u (by grind)

-- Each key gives the type of face and its unique transverse size.
-- On a trapezoid this is its leg, which together with area fixes both bases.
def faces (x y w a b c d : Rat) : List (Bool × Rat) :=
  [(decide (c=d),w*x),(decide (a=b),w*(1-y)),
   (decide (b=d),w*y),(decide (a=c),w*(1-x)),(decide (a=d),w*(y-x))]
theorem threeKeys (p : 0<x) (q : x<y) (r : y<1) (e : corrections x y t a b c d)
    (h : a=d) (k : b=c) {w : Rat} (g : 0<w) :
    faces x y w a b c d=[(false,w*x),(false,w*x),(false,w*y),(false,w*y),(true,w*(y-x))] ∧
    Count68.card (faces x y w a b c d)=3 := by
  obtain ⟨z,v⟩ := symmetric p q r e h k
  subst d;subst c
  have i := Rat.mul_lt_mul_of_pos_left q g
  have l : w*y≠w*x := by grind
  have u : 1-y=x := by grind
  have o : 1-x=y := by grind
  unfold faces
  simp only [v,Ne.symm v,decide_false,decide_true,u,o]
  constructor
  · trivial
  simp [List.eraseDups_cons,l,Count68.card]
end Frame68
