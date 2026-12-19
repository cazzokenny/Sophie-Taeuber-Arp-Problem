import Plus.Ring65Lift
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}
variable {A a b g m l u₀ v₀ x₀ y₀ : Int} {poly : List Int}

/-- A residue together with its finite list of verified corrections. -/
inductive Tower (A : Int) (poly : List Int) (m x : Int) : Int → Int → Prop where
  | first : Tower A poly m x m x
  | next {l r s} : Tower A poly m x l r → UnitAt l (der A r poly) →
      l^2∣hom A r 1 poly+(s-r)*der A r poly → Tower A poly m x (l^2) s

theorem Tower.preserve (t : Tower A poly m x₀ l y₀) (v : UnitAt m v₀)
    (p : m∣u₀-v₀*x₀) (h : hom A u₀ v₀ poly=0) :
    UnitAt l v₀ ∧ l∣u₀-v₀*y₀ := by
  induction t with
  | first => exact ⟨v,p⟩
  | next _ d c ih => exact ⟨ih.1.square,liftRoot ih.1 d h ih.2 c⟩

theorem UnitAt.factor (w : UnitAt m A) (h : v₀∣A) : UnitAt m v₀ := by
  obtain ⟨g,rfl⟩ := h
  obtain ⟨u,v,t⟩ := w
  exact ⟨g*u,v,by rwa [←Int.mul_assoc]⟩

theorem recover (p : v₀.natAbs.Coprime u₀.natAbs)
    (f : hom A u₀ v₀ poly=0) (hv : 0<v₀) (hu : 0<u₀) (b : u₀<2*v₀)
    (pos : 0<A) (u : UnitAt m A) (r : m∣u₀-v₀*x₀) (t : Tower A poly m x₀ l y₀)
    (limit : 2*A≤l) :
    let n := (A*y₀)%l
    0<n ∧ n<2*A ∧ v₀*n=A*u₀ ∧ hom A n A poly=0 := by
  have d := denDivide p (show v₀∣hom A u₀ v₀ poly by rw [f];exact Int.dvd_zero _)
  have z := (t.preserve (u.factor d) r f).2
  obtain ⟨g,w⟩ := d
  have gp : 0<g := by
    by_cases h : g≤0
    · have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hv) h;omega
    omega
  have lo := Int.mul_pos gp hu
  have hi : g*u₀<2*A := by
    rw [w,show 2*(v₀*g)=g*(2*v₀) by grind]
    exact Int.mul_lt_mul_of_pos_left b gp
  have eq : (A*y₀)%l=g*u₀ := by
    have q : l∣g*u₀-A*y₀ := by
      rw [w,show g*u₀-v₀*g*y₀=g*(u₀-v₀*y₀) by grind]
      exact Int.dvd_mul_of_dvd_right z
    have e := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd q)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at e
    exact e.symm
  dsimp only;rw [eq]
  refine ⟨lo,hi,by rw [w];grind,?_⟩
  have q := homScale A u₀ v₀ g poly
  rw [f,Int.mul_zero,Int.mul_comm g v₀,←w] at q
  exact q
#print axioms recover

end Ring65
