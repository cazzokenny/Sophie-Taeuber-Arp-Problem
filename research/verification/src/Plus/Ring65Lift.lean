import Plus.Ring65Horner
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}
variable {A a b g m l u₀ v₀ x₀ y₀ : Int} {poly : List Int}

def UnitAt (m a : Int) := ∃x y : Int,a*x=1+m*y
theorem UnitAt.cancel (u : UnitAt m a) (w : m∣a*b) : m∣b := by
  obtain ⟨x,y,h⟩ := u
  obtain ⟨z,t⟩ := w
  refine ⟨x*z-y*b,?_⟩
  calc b = x*(a*b)-b*(a*x-1) := by grind
       _ = _ := by rw [t,h];grind

theorem UnitAt.square (u : UnitAt m a) : UnitAt (m^2) a := by
  obtain ⟨x,y,h⟩ := u
  exact ⟨x*(1-m*y),-(y^2),by rw [←Int.mul_assoc,h];grind⟩
theorem UnitAt.pow (u : UnitAt m a) (n : Nat) : UnitAt m (a^n) := by
  obtain ⟨x,y,h⟩ := u
  induction n with
  | zero => exact ⟨1,0,by simp⟩
  | succ n ih =>
    obtain ⟨b,c,d⟩ := ih
    exact ⟨b*x,y+c+m*y*c,by rw [Int.pow_succ,show a^n*a*(b*x)=(a^n*b)*(a*x) by grind,d,h];grind⟩

theorem initialRoot (u : UnitAt m v₀) (h : hom A u₀ v₀ poly=0) (p : m∣u₀-v₀*x₀) :
    m∣hom A x₀ 1 poly := by
  obtain ⟨r,q⟩ := firstOrder A u₀ v₀ x₀ poly
  obtain ⟨t,d⟩ := p
  rw [h,Int.mul_zero,d] at q
  apply (u.pow (poly.length+1)).cancel
  refine ⟨-(v₀^poly.length*t*der A x₀ poly+m*t^2*r),?_⟩
  grind

/-- A certified Newton correction mod m^2 preserves every rational root
in the given residue class. -/
theorem liftRoot (uv : UnitAt m v₀) (ud : UnitAt m (der A x₀ poly))
    (h : hom A u₀ v₀ poly=0) (p : m∣u₀-v₀*x₀)
    (correction : m^2∣hom A x₀ 1 poly+(y₀-x₀)*der A x₀ poly) :
    m^2∣u₀-v₀*y₀ := by
  obtain ⟨r,q⟩ := firstOrder A u₀ v₀ x₀ poly
  obtain ⟨t,d⟩ := p
  obtain ⟨w,c⟩ := correction
  apply ud.square.cancel
  apply (uv.square.pow poly.length).cancel
  refine ⟨-(v₀^(poly.length+1)*w+t^2*r),?_⟩
  calc
    _ = v₀*hom A u₀ v₀ poly -
        v₀^(poly.length+1)*(hom A x₀ 1 poly+(y₀-x₀)*der A x₀ poly)-(u₀-v₀*x₀)^2*r := by
      rw [q,Int.pow_succ];grind
    _ = _ := by rw [c,h,d];grind
#print axioms initialRoot
#print axioms liftRoot

end Ring65
