import Plus.StepVizSupport
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

def variation (v : Board Rat) (i : Face) (x : Board Rat) :=
  v (i,false)*x (i,true)+v (i,true)*x (i,false)

def Interior (v : Board Rat) := ∀ i : Face,i≠0 → 0<v (i,false) ∧ 0<v (i,true)

def Fixed (x : Board Rat) := x (0,false)=0 ∧ x (0,true)=0

theorem variationLinear (v : Board Rat) (i : Face) : Linear (variation v i) := by
  intro x y t;unfold variation plus;grind

theorem totalVariation {v x : Board Rat} (a : Killed (D Rat) v) (b : Killed (D Rat) x) :
    total faces (fun i => variation v i x)=0 := isotropic v x a b

theorem sumPositive {I : Type} (L : List I) (f : I → Rat) (h : ∀ i∈L, 0≤f i) :
    0≤total L f := by
  induction L with
  | nil => simp [total];grind
  | cons a L ih =>
    have t := ih (fun i u => h i (by simp [u]))
    have := h a (by simp)
    change 0≤f a+total L f;grind

theorem eachZero {I : Type} (L : List I) (f : I → Rat) (h : ∀ i∈L, 0≤f i)
    (t : total L f=0) : ∀ i∈L, f i=0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    change f a+total L f=0 at t
    have g := h a (by simp)
    have v (i) (u : i∈L) := h i (by simp [u])
    have w := sumPositive L f v
    exact List.forall_mem_cons.mpr ⟨by grind,ih v (by grind)⟩

theorem oneLeft {i : Face} {f : Face → Rat} (t : total faces f=0)
    (h : ∀ j,j≠i → f j=0) : f i=0 := by
  rw [←oneSum faceOnce (allFaces i) f]
  refine Eq.trans ?_ t
  apply sumEq;intro j _
  by_cases u : j=i
  · simp [u]
  simp [u,h _ u]

theorem opposed {x y a b : Rat} (l : 0<a) (k : 0<b) (t : a*y+b*x=0) :
    0≤ -(x*y+x*y) ∧ (-(x*y+x*y)=0 → x=0 ∧ y=0) := by
  have g : 0≤x*x := by
    by_cases w : 0≤x
    · exact Rat.mul_nonneg w w
    have := Rat.mul_pos (by grind : 0< -x) (by grind : 0< -x);grind
  have z := congrArg (fun w => x*w) t
  dsimp only at z
  have d := Rat.mul_nonneg (show 0≤b by grind) g
  constructor
  · by_cases e : 0<x*y
    · have := Rat.mul_pos l e;grind
    grind
  intro h
  have p : x=0 := by
    by_cases v : 0<x
    · have := Rat.mul_pos k (Rat.mul_pos v v);grind
    by_cases v' : x<0
    · have := Rat.mul_pos k (Rat.mul_pos (by grind : 0< -x) (by grind : 0< -x));grind
    grind
  exact ⟨p,fieldCancel (a:=a) (by grind) (by grind)⟩

theorem injective {v x : Board Rat} (p : Interior v) (a : Killed (D Rat) v)
    (b : Killed (D Rat) x) (z : Fixed x)
    (t : ∀ i : Face,i≠0 → i≠1 → variation v i x=0) : ∀ i,x i=0 := by
  have r (i : Face) (l : i≠1) : variation v i x=0 := by
    by_cases w : i=0
    · unfold variation;rw [w,z.1,z.2];grind
    exact t i w l
  have g (i : Face) : variation v i x=0 := by
    by_cases w : i=1
    · rw [w];exact oneLeft (totalVariation a b) r
    exact r i w
  let f (i : Face) := -(x (i,false)*x (i,true)+x (i,true)*x (i,false))
  have e (i : Face) : 0≤f i ∧ (f i=0 → x (i,false)=0 ∧ x (i,true)=0) := by
    by_cases w : i=0
    · rw [w];unfold f;rw [z.1,z.2];grind
    have q := opposed (x:=x (i,false)) (y:=x (i,true)) (p _ w).1 (p _ w).2 (g i)
    unfold f;grind
  have y : total faces f=0 := by
    have s := isotropic _ _ b b
    calc
      _ = (-1)*metricB x x := by
        unfold metricB;rw [←mulSum];apply sumEq;intro i _;unfold f;grind
      _ = _ := by rw [s];grind
  rintro ⟨i,c⟩
  have k := (e i).2 (eachZero faces f (fun j _ => (e j).1) y _ (allFaces i))
  cases c;exact k.1;exact k.2
end Frame09
