import Plus.TwinMatch
open Poly Poly.Edge Contact Fork
namespace Two20
set_option maxHeartbeats 3400000
set_option linter.unusedSectionVars false
variable {p : Nat} {x y z a b c d : Rat}

variable {F H : Figure} {s t : Row} {i : Axis}

theorem scaledArea (l : Large p) (g : Good p F) (m : mildFigure p F) (i : Axis)
    (x' : ¬O p x) (y' : ¬O p y) :
    tiny p (((F i).u*(F i).h+(F (nxt i)).u*(F (prev i)).u)*(x⁻¹*y⁻¹)) := by
  obtain ⟨v,t,h⟩ := l.smallInv x'
  exact (((l.smallInv y').mul t).mul (sumArea g m i)).change (by rw [h];grind)

theorem minusPair (l : Large p) (g : Good p F) (m : mildFigure p F) (d : deep p F)
    (u : Good p H) (n : mildFigure p H) (b : Balance p F H) (i : Axis) :
    tiny p (((H (nxt i)).u*(F (nxt i)).u⁻¹)*((H (prev i)).u*(F (prev i)).u⁻¹)+1) := by
  let w := (F (nxt i)).u⁻¹*(F (prev i)).u⁻¹
  have eq : ((F (nxt i)).u*(F (prev i)).u)*w=1 := by
    calc
      _ = ((F (nxt i)).u*(F (nxt i)).u⁻¹)*((F (prev i)).u*(F (prev i)).u⁻¹) := by unfold w;grind
      _ = _ := by rw [Rat.mul_inv_cancel _ (Fork.nz (d _)),Rat.mul_inv_cancel _ (Fork.nz (d _))];grind
  have s := scaledArea l g m i (d (nxt i)) (d (prev i))
  have t := scaledArea l u n i (d (nxt i)) (d (prev i))
  have reg : O p ((F i).u*(F i).h*w) := by
    apply (s.reg.sub (oneO p)).change;unfold w at *;grind
  have v := (paired l (b i) (m i) (n i) (d i) (high l g m d i)).2
  have k : (F i).h≠0 := by have := g.pos i;grind
  have cancel : ((H i).u*(F i).u⁻¹)*((H i).h*(F i).h⁻¹)*((F i).u*(F i).h*w)=(H i).u*(H i).h*w := by
    calc
      _ = ((F i).u*(F i).u⁻¹)*((F i).h*(F i).h⁻¹)*((H i).u*(H i).h*w) := by grind
      _ = _ := by rw [Rat.mul_inv_cancel _ (Fork.nz (d _)),Rat.mul_inv_cancel _ k];grind
  have q : tiny p ((H i).u*(H i).h*w+(F i).u*(F i).h*w) := by
    apply (v.mul reg).change;rw [←cancel];grind
  apply ((s.add t).sub q).change
  unfold w at *;grind

theorem diffSigns (l : Large p) (a : tiny p (x*y+1)) (u : tiny p (x-z))
    (b : tiny p (y-z)) (k : z=1 ∨ z= -1) : False := by
  have h : O p z := by rcases k with rfl|rfl;exact oneO _;exact (oneO _).neg
  exact l.two ((a.sub (u.product b h h)).change (by rcases k with rfl|rfl <;> grind))

theorem impossibleSigns (l : Large p) (a : signed p x) (b : signed p y) (c : signed p z)
    (t : tiny p (x*y+1)) (u : tiny p (y*z+1)) (v : tiny p (z*x+1)) : False := by
  have e {i j : Rat} (k : tiny p (i*j+1)) :
      ¬(tiny p (i-1) ∧ tiny p (j-1)) ∧ ¬(tiny p (i-(-1)) ∧ tiny p (j-(-1))) :=
    ⟨fun s => diffSigns l k s.1 s.2 (.inl rfl),fun s => diffSigns l k s.1 s.2 (.inr rfl)⟩
  have := e t;have := e u;have := e v
  unfold signed at a b c;grind

theorem oneDirection (l : Large p) (g : Good p F) (m : mildFigure p F)
    (u : Good p H) (n : mildFigure p H) (b : Balance p F H) : solo p F := by
  apply single l g m;intro d
  have a (i) := (paired l (b i) (m i) (n i) (d i) (high l g m d i)).1
  have h := minusPair l g m d u n b
  exact impossibleSigns l (a .x) (a .y) (a .z) (h .z) (h .x) (h .y)
end Two20
