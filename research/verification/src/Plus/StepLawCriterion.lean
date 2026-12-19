import Plus.StepLawProduct
open Poly Gaps05 Curve05 Entries05 Guill05
namespace Local05
set_option maxHeartbeats 1200000
variable {p : Nat} {S : Int → Int → Type}

/-- The torsion factor is four. The criterion is a hypothesis,
including when specialized to the explicit two-covering model. -/
def FiniteCriterion (p : Nat) (S : Int → Int → Type) :=
  ∀ i j, Parameters p i j → ∀ n : Nat, n≤1 → Order (S i j) (4*2^n) →
    RankAtLeast (left p i) (right p i j) n ∧ ¬RankAtLeast (left p i) (right p i j) (n+1)

def Compare (p : Nat) (S : Int → Int → Type) := ∀ i j, Parameters p i j →
  ∃ f : Descent p i j → S i j, (∀ a b,f a=f b → a=b) ∧ ∀ y,∃ x,f x=y

theorem transfer {A B : Type} {n : Nat} (g : Order A n)
    (u : ∃ f : A → B, (∀ a b,f a=f b → a=b) ∧ ∀ y,∃ x,f x=y) : Order B n := by
  obtain ⟨L,d,l,h⟩ := g
  obtain ⟨f,i,v⟩ := u
  refine ⟨L.map f,List.pairwise_map.mpr (List.Pairwise.imp (fun ne e => ne (i _ _ e)) d),
    by rw [List.length_map,l],?_⟩
  intro y
  obtain ⟨x,rfl⟩ := v y
  exact List.mem_map.mpr ⟨x,h x,rfl⟩

theorem withComparison (u : Compare p S) {i j : Int} (k : Parameters p i j) :
    Order (S i j) (size (p%24) i j) := transfer (descentOrder k) (u _ _ k)

theorem eightFromFinite (u : Compare p S) (v : FiniteCriterion p S) : Eight p := by
  intro i j k e
  have w := withComparison u k
  rw [e] at w
  exact (positivePoint k).mp ⟨1,by decide,(v _ _ k 1 (by decide) w).1⟩

def Conclusions (p : Nat) :=
  Chart p (Has p) ∧
  ((p=11 ∧ ∀ n, ¬Fits p n) ∨ (11<p ∧ Chart p (Fits p))) ∧
  (p%24=1 → (casesIJ.all fun ij => decide (8<size (p%24) ij.1 ij.2))=true)

theorem conditionalChart (h : IsPrime p) (l : 11≤p) (u : Compare p S)
    (v : FiniteCriterion p S) : Conclusions p :=
  ⟨planeChart h l (eightFromFinite u v),hexChart h l (eightFromFinite u v),unresolved⟩

theorem explicitChart (h : IsPrime p) (l : 11≤p) (v : FiniteCriterion p (Descent p)) :
    Conclusions p :=
  conditionalChart h l (fun _ _ _ => ⟨id,fun _ _ e => e,fun y => ⟨y,rfl⟩⟩) v

#print axioms conditionalChart
#print axioms explicitChart
end Local05
