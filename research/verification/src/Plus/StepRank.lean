import Plus.StepOrder
open Poly Peel Gaps05 Density05 Guill05
namespace Curve05
set_option maxHeartbeats 1000000
variable {p n : Nat} {i j : Int} {X Y A B : Rat}

theorem zeroProduct {a b : Rat} (h : a*b=0) : a=0 ∨ b=0 := by
  by_cases u : a=0
  · exact .inl u
  right
  rw [←Rat.one_mul b,←Rat.inv_mul_cancel a u,Rat.mul_assoc,h,Rat.mul_zero]

theorem rootList (f : On A B X Y) : Y=0 ↔ X=0 ∨ X= -A ∨ X= -B := by
  unfold On at f
  constructor
  · intro e
    have t := zeroProduct (show X*(X+A)*(X+B)=0 by grind)
    rcases t with k|k
    · have := zeroProduct k; grind
    grind
  intro d
  have k : Y*Y=0 := by rcases d with e|e|e <;> rw [e] at f <;> grind
  exact (zeroProduct k).elim id id

theorem torsion (h : Parameters p i j) (L : Law (left p i) (right p i j))
    (f : On (left p i) (right p i j) X Y) :
    L.FiniteOrder (.affine X Y f) ↔ X=0 ∨ X= -left p i ∨ X= -right p i j := by
  rw [←rootList f]
  constructor
  · intro e;exact (repeatsIff h f).mp (L.periodic _ e)
  intro d;subst Y;exact L.two _ f

theorem fourPoints (h : Parameters p i j) (L : Law (left p i) (right p i j))
    (P : Point (left p i) (right p i j)) :
    L.FiniteOrder P ↔ P=.infinity ∨ ∃ (X : Rat) (f : On (left p i) (right p i j) X 0),
      (X=0 ∨ X= -left p i ∨ X= -right p i j) ∧ P=.affine X 0 f := by
  constructor
  · intro e
    cases P with
    | infinity => exact .inl rfl
    | affine x y f =>
      have q := (torsion h L f).mp e
      have d := (rootList f).mpr q
      subst y;exact .inr ⟨x,f,q,rfl⟩
  rintro (rfl|⟨x,f,_,rfl⟩)
  · exact ⟨1,by decide,by simp [Law.times,L.lzero]⟩
  exact L.two _ f

def InfinitePoint (L : Law A B) := ∃ P, ¬L.FiniteOrder P

theorem infiniteIff (h : Parameters p i j) (L : Law (left p i) (right p i j)) :
    InfinitePoint L ↔ Ordinary p i j := by
  constructor
  · rintro ⟨P,g⟩
    cases P with
    | infinity => exact False.elim (g ((fourPoints h L _).mpr (.inl rfl)))
    | affine x y f =>
      exact ⟨x,y,f,fun e => g ((torsion h L f).mpr ((rootList f).mp e))⟩
  rintro ⟨x,y,f,n⟩
  exact ⟨.affine x y f,fun d => n ((rootList f).mpr ((torsion h L f).mp d))⟩

def Family (p : Nat) := ∀ i j, Parameters p i j → Law (left p i) (right p i j)
def Test (L : Family p) (q : Nat) (i j : Int) :=
  q=p ∧ ∃ h : Parameters p i j, InfinitePoint (L i j h)

theorem rankThreshold (hp : IsPrime p) (lp : 11≤p) (L : Family p) :
    (∃ m, m≤n ∧ Has p m) ↔ Threshold (Test L) p n := by
  apply criterion hp lp
  intro i j h
  exact ⟨fun ⟨_,k,g⟩ => (infiniteIff k _).mp g, fun g => ⟨rfl,h,(infiniteIff h _).mpr g⟩⟩
#print axioms rankThreshold
end Curve05
