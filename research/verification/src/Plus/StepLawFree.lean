import Plus.StepLawIntegers
open Poly Peel Gaps05
namespace Curve05
set_option maxHeartbeats 1100000
variable {A B : Rat} {p n : Nat} {i j : Int}

/-- An independent n-tuple is given by its injective linear-combination
map from the free abelian group on n generators. -/
def RankAtLeast (A B : Rat) (n : Nat) : Prop :=
  ∃ f : (Fin n → Int) → Point A B, f (fun _ => 0)=.infinity ∧
    (∀ u v, f (fun k => u k+v k)=plus (f u) (f v)) ∧
    (∀ u v, f u=f v → u=v)

def Positive (A B : Rat) := ∃ n : Nat, 0<n ∧ RankAtLeast A B n
def RankPos (p : Nat) (i j : Int) := Positive (left p i) (right p i j)

theorem rankOne (s : Smooth A B) (g : InfinitePoint (group s)) : RankAtLeast A B 1 := by
  obtain ⟨P,h⟩ := g
  refine ⟨fun u => scaleZ s P (u 0),?_,fun _ _ => scaleAdd s P _ _,?_⟩
  · exact leftId _
  intro u v e
  funext i
  rw [show i=0 by omega]
  exact scaleInj h _ _ e

theorem rankWitness (s : Smooth A B) (h : Positive A B) : InfinitePoint (group s) := by
  obtain ⟨n,k,f,zero,add,inj⟩ := h
  let P := f (fun _ => 1)
  have w (m : Nat) : mult s P m=f (fun _ => (m:Int)) := by
    induction m with
    | zero => exact zero.symm
    | succ m ih =>
      rw [multSum,ih,multOne,Int.natCast_succ,add (fun _ => (m:Int)) (fun _ => 1)]
  refine ⟨P,?_⟩
  rintro ⟨m,l,d⟩
  have e := inj (fun _ => (m:Int)) (fun _ => 0) (by rw [←w,zero];exact d)
  have z : (m:Int)=0 := congrFun e ⟨0,k⟩
  omega

theorem positiveIff (s : Smooth A B) : Positive A B ↔ InfinitePoint (group s) :=
  ⟨rankWitness s,fun h => ⟨1,by decide,rankOne s h⟩⟩

theorem positivePoint (h : Parameters p i j) : RankPos p i j ↔ Ordinary p i j :=
  (positiveIff (smooth h)).trans (infiniteIff h _)

theorem rankGaps (h : Parameters p i j) : RankPos p i j ↔ Gaps p i j :=
  (positivePoint h).trans (pointIff h)

theorem rankDense (h : Parameters p i j) (g : RankPos p i j)
    {l r : Rat} (a : 0≤l) (b : l<r) :
    ∃ x y z : Rat, 0<x ∧ 0<y ∧ 0<z ∧ y^2-x^2=6*i*p ∧ z^2-y^2=6*j*p ∧ l<x ∧ x<r := by
  obtain ⟨x,y,z,u,v,e,f,q,t⟩ := Density05.density h ((rankGaps h).mp g) a b
  exact ⟨x,y,z,by grind,e,f,q,t,u,v⟩
end Curve05
