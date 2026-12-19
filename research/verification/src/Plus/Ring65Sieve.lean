import Plus.Ring65Recover
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}
variable {A a b g m l u₀ v₀ x₀ y₀ : Int} {poly : List Int}

theorem residue (h : UnitAt m v₀) (p : 0<m) (a : Int) :
    ∃x : Int,0≤x ∧ x<m ∧ m∣a-v₀*x := by
  obtain ⟨r,w,t⟩ := h
  refine ⟨(a*r)%m,Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ p,?_⟩
  refine ⟨v₀*((a*r)/m)-a*w,?_⟩
  rw [Int.emod_def]
  calc
    _ = a*(1-v₀*r)+v₀*(m*(a*r/m)) := by grind
    _ = _ := by rw [t];grind

def Trace (A : Int) (poly : List Int) (m : Int) (out : List Int) := ∀x : Int,
  0≤x → x<m → m∣hom A x 1 poly → ∃l y,Tower A poly m x l y ∧ 2*A≤l ∧
    let n := (A*y)%l
    0<n → n<2*A → hom A n A poly=0 → n∈out

/-- A certificate only has to address the root residues modulo m.
The scaled numerators it produces cover the full open height interval. -/
theorem rationalSieve {out : List Int} (c : Trace A poly m out) (pos : 0<A)
    (h : 0<m) (unit : UnitAt m A)
    (p : v₀.natAbs.Coprime u₀.natAbs) (f : hom A u₀ v₀ poly=0)
    (hv : 0<v₀) (hu : 0<u₀) (b : u₀<2*v₀) :
    ∃n∈out,0<n ∧ n<2*A ∧ v₀*n=A*u₀ ∧ hom A n A poly=0 := by
  have d := denDivide p (show v₀∣hom A u₀ v₀ poly by rw [f];exact Int.dvd_zero _)
  have v := unit.factor d
  obtain ⟨x,l,g,r⟩ := residue v h u₀
  obtain ⟨w,y,t,k,m⟩ := c x l g (initialRoot v f r)
  obtain ⟨a,b',e,j⟩ := recover p f hv hu b pos unit r t k
  exact ⟨_,m a b' j,a,b',e,j⟩

theorem noRoot {out : List Int} (c : Trace A poly m out) (pos : 0<A)
    (h : 0<m) (unit : UnitAt m A) (e : out=[])
    (p : v₀.natAbs.Coprime u₀.natAbs) (hv : 0<v₀) (hu : 0<u₀) (b : u₀<2*v₀) :
    hom A u₀ v₀ poly≠0 := by
  intro f
  obtain ⟨_,t,_⟩ := rationalSieve c pos h unit p f hv hu b
  rw [e] at t;contradiction
#print axioms rationalSieve
#print axioms noRoot

end Ring65
