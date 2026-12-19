import Plus.SkewSection
open Std Lean.Grind
namespace Frames39
open Minty Slice
set_option maxHeartbeats 1600000
variable {K I : Type} [Field K]

/-- A basis of the p-dimensional support space. R and S are the two
residual rows before descent. Four-slot faces have zero residuals. -/
structure Support (I K : Type) [Field K] where
  L : List I
  nodup : L.Nodup
  all : ∀ i,i∈L
  W : Vec I K → Vec I K
  Z : Vec I K → Vec I K
  R : Vec I K → Vec I K
  S : Vec I K → Vec I K
  side : Vec I K → K
  lw : mapsLin W
  lz : mapsLin Z
  lr : mapsLin R
  ls : mapsLin S
  length : ∀ x y t,side (move x y t)=side x+t*side y
  recover : ∀ q,(∀ i,W q i=0) → (∀ i,Z q i=0) → (∀ i,R q i=0) →
    (∀ i,S q i=0) → ∀ i,q i=0
  area : ∀ q,total L (fun i => W q i*Z q i-R q i*R q i-S q i*S q i)=3*(side q)^2

namespace Support
variable (D : Support I K)
def omega (x y : Vec I K) :=
  total D.L (fun i => D.W x i*D.Z y i-D.R x i*D.R y i-D.S x i*D.S y i)
     -3*D.side x*D.side y

theorem alternating (x : Vec I K) : D.omega x x=0 := by
  unfold omega;rw [D.area];grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
theorem left (x y z : Vec I K) (t : K) :
    D.omega (move x y t) z=D.omega x z+t*D.omega y z := by
  have e : (fun i => D.W (move x y t) i*D.Z z i-D.R (move x y t) i*D.R z i-
      D.S (move x y t) i*D.S z i) =
      fun i => (D.W x i*D.Z z i-D.R x i*D.R z i-D.S x i*D.S z i)+
        t*(D.W y i*D.Z z i-D.R y i*D.R z i-D.S y i*D.S z i) := by
    funext i;rw [D.lw,D.lr,D.ls];unfold move;grind
  unfold omega;rw [e,totalPlus,sumScale,D.length];grind

theorem right (x y z : Vec I K) (t : K) :
    D.omega z (move x y t)=D.omega z x+t*D.omega z y := by
  have e : (fun i => D.W z i*D.Z (move x y t) i-D.R z i*D.R (move x y t) i-
      D.S z i*D.S (move x y t) i) =
      fun i => (D.W z i*D.Z x i-D.R z i*D.R x i-D.S z i*D.S x i)+
        t*(D.W z i*D.Z y i-D.R z i*D.R y i-D.S z i*D.S y i) := by
    funext i;rw [D.lz,D.lr,D.ls];unfold move;grind
  unfold omega;rw [e,totalPlus,sumScale,D.length];grind
theorem flip (x y : Vec I K) : D.omega x y= -D.omega y x := by
  have z := D.alternating (move x y 1)
  rw [D.left,D.right,D.right,D.alternating,D.alternating] at z;grind
omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem lengthSub (x y : Vec I K) :
    D.side (diff x y)=D.side x-D.side y := by
  rw [show diff x y=move x y (-1) by funext;unfold move diff;grind,D.length];grind

theorem vanishing (x : Vec I K) (h : ∀ i,D.W x i=0) :
    D.side x=0 ∧ (∀ i,D.R x i=0) ∧ (∀ i,D.S x i=0) := by
  let f := fun i => D.W x i*D.Z x i-D.R x i*D.R x i-D.S x i*D.S x i
  have t := equality D.L f (by
    intro i _
    have := OrderedRing.sq_nonneg (a:=D.R x i)
    have := OrderedRing.sq_nonneg (a:=D.S x i)
    unfold f;rw [h];grind)
  have a : total D.L f=3*(D.side x)^2 := D.area _
  have j := t.1
  have z : D.side x=0 := by
    by_cases p : D.side x=0
    · exact p
    have := OrderedRing.sq_pos p;grind
  rw [z] at a
  have r (i : I) : D.R x i=0 ∧ D.S x i=0 := by
    have p := t.2 (by grind) i (D.all i)
    unfold f at p;rw [h] at p
    constructor
    · by_cases b : D.R x i=0
      · exact b
      have := OrderedRing.sq_nonneg (a:=D.S x i)
      have := OrderedRing.sq_pos b;grind
    · by_cases b : D.S x i=0
      · exact b
      have := OrderedRing.sq_nonneg (a:=D.R x i)
      have := OrderedRing.sq_pos b;grind
  exact ⟨z,fun i => (r i).1,fun i => (r i).2⟩

theorem descends {x y : Vec I K} (h : D.W x=D.W y) :
    D.side x=D.side y ∧ D.R x=D.R y ∧ D.S x=D.S y ∧ ∀ z,D.omega z x=D.omega z y := by
  obtain ⟨l,r,s⟩ := D.vanishing (diff x y) (by
    intro i;rw [D.lw.sub,h];unfold diff;grind)
  rw [D.lengthSub] at l
  have R : D.R x=D.R y := by
    funext i;have p := r i;rw [D.lr.sub] at p;unfold diff at p;grind
  have S : D.S x=D.S y := by
    funext i;have p := s i;rw [D.ls.sub] at p;unfold diff at p;grind
  have g : D.side x=D.side y := by grind
  refine ⟨g,R,S,?_⟩
  intro z;rw [D.flip z x,D.flip z y];unfold omega;rw [h,R,S,g]
#print axioms descends
end Support
end Frames39
