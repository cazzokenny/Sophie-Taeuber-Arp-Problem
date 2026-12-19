import Plus.StepVizLayout
import Plus.StepSelCanonical
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

open Sel05
variable {K : Type} [Field K] [Domain K]

noncomputable def whole (K : Type) [Field K] [Domain K] (m : Mark) (i j : Support) :=
  (Scalars.emb K).f (boundary m i j)

def minorK (M : Support → Support → K) (a b x y : Support) :=
  M a x*M b y-M a y*M b x

def detK (M : Support → Support → K) (a b c x y z : Support) :=
  M a x*minorK M b c y z-M a y*minorK M b c x z+M a z*minorK M b c x y

def RankTwo (M : Support → Support → K) :=
  (∃ a b x y,minorK M a b x y≠0) ∧ ∀ a b c x y z,detK M a b c x y z=0

theorem keepRank (K : Type) [Field K] [Domain K] (m : Mark) :
    RankTwo (whole K m) ↔ Two (boundary m) := by
  let g := Scalars.emb K
  have e (x : Rat) : g.f x=0 ↔ x=0 :=
    ⟨fun h => Classical.byContradiction fun t => g.nz t h,fun h => h.symm ▸ g.zero⟩
  have r (a b x y) : minorK (whole K m) a b x y=g.f (minor (boundary m) a b x y) := by
    unfold minorK minor whole;rw [g.sub,g.mul,g.mul]
  have s (a b c x y z) : detK (whole K m) a b c x y z=g.f (det3 (boundary m) a b c x y z) := by
    unfold detK det3;rw [r,r,r,g.add,g.sub,g.mul,g.mul,g.mul];rfl
  simp only [RankTwo,Two,r,s,e,ne_eq]

def spanK (u : Support → K) : Board K
  | (i,false) => total vx (fun a => (X a i:K)*u (.inl a))
  | (i,true) => total vy (fun b => (Y b i:K)*u (.inr b))

noncomputable def summed (a : Face → K) (f : Face → Rat) :=
  total faces (fun i => a i*(Scalars.emb K).f (f i))

theorem summedZero (a : Face → K) {f : Face → Rat} (p : ∀ i,f i=0) : summed a f=0 := by
  apply sumZero;intro i _;simp only [p,Hom.zero];grind

omit [Domain K] in
theorem homTotal {I : Type} (L : List I) (f : I → Rat) (g : Hom Rat K) :
    g.f (total L f)=total L (fun i => g.f (f i)) := by
  induction L with
  | nil => exact g.zero
  | cons a L ih => simp only [total,List.map_cons,List.sum_cons,g.add] at *;rw [ih]

theorem distribute {I : Type} (L : List I) (b : I → Int) (f : Face → I → Rat) (a : Face → K) :
    total L (fun i => (b i:K)*summed a (fun j => f j i))=
      summed a (fun j => total L (fun i => (b i:Rat)*f j i)) := by
  unfold summed
  have c (t : Int) : (Scalars.emb K).f (t:Rat)=(t:K) := Scalars.cast K t
  simp only [homTotal,Hom.mul,c,←mulSum]
  rw [crossSum L faces (fun i j => (b i:K)*(a j*(Scalars.emb K).f (f j i)))]
  apply sumEq;intro i _;apply sumEq;intro j _;grind

theorem spanSum (a : Face → K) (r : Face → Support → Rat) (i : Slot) :
    spanK (fun b => summed a (fun j => r j b)) i=summed a (fun j => spans (r j) i) := by
  obtain ⟨i,b⟩ := i;cases b
  · exact distribute vx (fun j => X j i) (fun l j => r l (.inl j)) a
  exact distribute vy (fun j => Y j i) (fun l j => r l (.inr j)) a
end Frame09
