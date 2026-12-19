import Plus.GroupEquality
open Std Lean.Grind
namespace Frames39.Grouping
open Minty Slice
set_option maxHeartbeats 1800000
variable {I K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def delta (r : I → I) (x : I → K) := fun i => x i-x (r i)

/-- Standard rank lower bound in dual form. A linear combination of the
    output coordinates maps onto K^n. These coordinates are those of D_F^T,
    padded at reference rows by identically zero functionals. -/
def rankAtLeast (D : Support I K) (r : I → I) (n : Nat) :=
  ∃ F : (I → K) → (I → K) → Fin n → K,
    (∀ x y u v t, F (move x y t) (move u v t)=move (F x u) (F y v) t) ∧
    ∀ a,∃ q,F (delta r (D.W q)) (delta r (D.Z q))=a

variable [DecidableEq I]
def nonref (L : List I) (r : I → I) := L.filter (fun i => decide (r i≠i))
def refs (L : List I) (r : I → I) := L.filter (fun i => decide (r i=i))

theorem lengthRef (L : List I) (r : I → I) :
    (nonref L r).length=L.length-(refs L r).length := by
  have e : (nonref L r).length+(refs L r).length=L.length := by
    induction L with
    | nil => rfl
    | cons i l ih =>
      by_cases h : r i=i <;> simp [nonref,refs,h] at * <;> omega
  omega

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem liftCoordinates (L : List I) (h : L.Nodup) (t : Fin L.length → K) :
    ∃ f : I → K, (∀ i,i∉L → f i=0) ∧ ∀ j,f (L.get j)=t j := by
  induction L with
  | nil => exact ⟨fun _ => 0,fun _ _ => rfl,fun j => Fin.elim0 j⟩
  | cons i l ih =>
    obtain ⟨n,p⟩ := List.nodup_cons.mp h
    obtain ⟨g,a,e⟩ := ih p (fun j => t j.succ)
    refine ⟨fun k => if k=i then t (0 : Fin (l.length+1)) else g k,?_,?_⟩
    · intro k m;simp at m;simp [m.1,a k m.2]
    intro j;cases j using Fin.cases with
    | zero => simp
    | succ k =>
      have w : l.get k≠i := by intro b;exact n (b ▸ List.get_mem l k)
      change (if l.get k=i then t (0 : Fin (l.length+1)) else g (l.get k))=t k.succ
      rw [if_neg w];exact e k

variable (D : Support I K) (r : I → I)
def sums (L : List I) (x y : I → K) : Fin L.length → K :=
  fun j => x (L.get j)+y (L.get j)

theorem independent (h : ∀ i,r (r i)=r i) :
    ∀ a : Fin (nonref D.L r).length → K, ∃ q,
      sums (nonref D.L r) (delta r (D.W q)) (delta r (D.Z q))=a := by
  intro a
  obtain ⟨f,m,b⟩ := liftCoordinates (nonref D.L r) (D.nodup.sublist List.filter_sublist) a
  obtain ⟨q,e⟩ := sumOnto D f
  refine ⟨q,?_⟩
  funext j
  let i := (nonref D.L r).get j
  have y := congrFun e i
  have l := congrFun e (r i)
  have z := m (r i) (by simp [nonref,h])
  have w : f i=a j := b j
  change (D.W q i-D.W q (r i))+(D.Z q i-D.Z q (r i))=a j
  unfold factorSum at y l;grind

theorem rankLower (h : ∀ i,r (r i)=r i) :
    rankAtLeast D r (D.L.length-(refs D.L r).length) := by
  rw [←lengthRef]
  exact ⟨sums _,by intro x y u v t;funext j;unfold sums move;grind,independent D r h⟩
#print axioms rankLower
end Frames39.Grouping
