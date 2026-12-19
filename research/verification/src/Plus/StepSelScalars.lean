import Plus.StepSelHomogeneous
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000


variable {K : Type} [Field K] [Domain K]
namespace Scalars

def Presents (x : Rat) (a b : Int) := b≠0 ∧ (b:Rat)*x=a

theorem existsRep (x : Rat) : ∃ a b,Presents x a b := by
  have p := x.den_pos
  have n : (x.den:Int)≠0 := by omega
  refine ⟨x.num,x.den,n,?_⟩
  have h := Rat.div_mul_cancel (a:=(x.num:Rat)) (castNZ Rat n)
  rw [←Rat.divInt_eq_div,Rat.num_divInt_den] at h
  grind

theorem common {x : Rat} {a b c d : Int} (g : Presents x a b) (h : Presents x c d) :
    d*a=b*c := by
  apply Rat.intCast_inj.mp
  rw [Rat.intCast_mul,Rat.intCast_mul,←g.2,←h.2];grind

theorem universal (K : Type) [Field K] [Domain K] (x : Rat) :
    ∃ y : K,∀ a b,Presents x a b → (b:K)*y=a := by
  obtain ⟨a,b,g⟩ := existsRep x
  have u := castNZ K g.1
  obtain ⟨y,e⟩ := solveK u (a:K)
  refine ⟨y,fun c d h => cancel u ?_⟩
  have t := congrArg (fun m : Int => (m:K)) (common g h)
  dsimp only at t
  grind

noncomputable def rat (K : Type) [Field K] [Domain K] (x : Rat) : K :=
  Classical.choose (universal K x)

theorem denotes (K : Type) [Field K] [Domain K] {x : Rat} {a b : Int}
    (g : Presents x a b) : (b:K)*rat K x=a :=
  Classical.choose_spec (universal K x) a b g

theorem cast (K : Type) [Field K] [Domain K] (a : Int) : rat K a=a := by
  have t := denotes K (show Presents a a 1 from ⟨by decide,by grind⟩);grind

noncomputable def emb (K : Type) [Field K] [Domain K] : Hom Rat K where
  f := rat K
  one := by have t := cast K 1;rw [show ((1:Int):Rat)=1 by decide] at t;grind
  add := by
    intro x y
    obtain ⟨a,b,g⟩ := existsRep x
    obtain ⟨c,d,h⟩ := existsRep y
    have n := Int.mul_ne_zero g.1 h.1
    have w : Presents (x+y) (a*d+b*c) (b*d) := by
      exact ⟨n,by have := g.2;have := h.2;grind⟩
    apply cancel (castNZ K n)
    rw [denotes K w]
    have := denotes K g;have := denotes K h;grind
  mul := by
    intro x y
    obtain ⟨a,b,g⟩ := existsRep x
    obtain ⟨c,d,h⟩ := existsRep y
    have n := Int.mul_ne_zero g.1 h.1
    have w : Presents (x*y) (a*c) (b*d) := by
      exact ⟨n,by have := g.2;have := h.2;grind⟩
    apply cancel (castNZ K n)
    rw [denotes K w]
    have := denotes K g;have := denotes K h;grind
end Scalars

omit [Domain K] in
theorem Hom.nz {L : Type} [Field L] [Domain L] (g : Hom K L) {x : K} (k : x≠0) : g.f x≠0 :=
  unitNZ (g.unit (x:=x) (solveK k 1))

omit [Domain K] in
theorem Same.map {L : Type} [Field L] [Domain L] (g : Hom K L) {a b : K} (h : Same a b) :
    Same (g.f a) (g.f b) := by
  obtain ⟨x,l,rfl⟩ := h;exact ⟨g.f x,g.nz l,by rw [g.mul,g.mul]⟩
end Sel05
