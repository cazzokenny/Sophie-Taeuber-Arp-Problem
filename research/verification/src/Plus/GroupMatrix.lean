import Plus.GroupRank
open Std Lean.Grind
namespace Frames39.Grouping
open Minty Slice
set_option maxHeartbeats 1800000
variable {I K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

variable {J : Type} {D : Support I K} {r : I → I} {n : Nat}

/-- Pair of transposed column families on all run labels. The column
    giving a width is called D_z, and the one giving a second factor D_w.
    On unselected faces or singleton groups, only the zero differences matter. -/
structure Columns (J : Type) (D : Support I K) (r : I → I) where
  dz : (J → K) → (I → K)
  dw : (J → K) → (I → K)
  lz : ∀ x y t,dz (move x y t)=move (dz x) (dz y) t
  lw : ∀ x y t,dw (move x y t)=move (dw x) (dw y) t
  run : (I → K) → (J → K)
  reads : ∀ q,delta r (dz (run q))=delta r (D.W q) ∧ delta r (dw (run q))=delta r (D.Z q)

def Columns.rank (C : Columns J D r) (n : Nat) :=
  ∃ F : (I → K) → (I → K) → Fin n → K,
    (∀ x y u v t, F (move x y t) (move u v t)=move (F x u) (F y v) t) ∧
    ∀ a,∃ q,F (delta r (C.dz q)) (delta r (C.dw q))=a

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem Columns.restrict (C : Columns J D r) (b : rankAtLeast D r n) :
    C.rank n := by
  obtain ⟨f,l,s⟩ := b
  refine ⟨f,l,?_⟩
  intro a
  obtain ⟨q,u⟩ := s a
  exact ⟨C.run q,by rw [(C.reads q).1,(C.reads q).2,u]⟩

inductive Kind | parallel | trapezoid | unused
def sides (k : Kind) (w z : K) : List K := match k with
  | .parallel => [w,z,w,z]
  | .trapezoid => [z+w/2,w,z-w/2,w]
  | .unused => []

def likeTypes (r : I → I) (kind : I → Kind) :=
  ∀ i j,r i=r j → i≠j → kind i=kind j ∧ kind i≠.unused

/-- Four-slot tiles have zero residuals. The other tiles are singleton classes. -/
def measured (D : Support I K) (q : I → K) (kind : I → Kind) :=
  ∀ i,kind i≠.unused → 0<D.W q i ∧ 0<D.Z q i ∧ D.R q i=0 ∧ D.S q i=0

variable [DecidableEq I]
theorem matrixCriterion (C : Columns J D r) (idemp : ∀ i,r (r i)=r i)
    {kind : I → Kind} (types : likeTypes r kind) {A : K} {q : I → K}
    (areas : D.equalAreas A q) (m : measured D q kind) :
    C.rank (D.L.length-(refs D.L r).length) ∧
    (¬C.rank (D.L.length-(refs D.L r).length+1) →
      ∀ i j,r i=r j →
        sides (kind i) (D.W q i) (D.Z q i)=sides (kind j) (D.W q j) (D.Z q j)) := by
  have e : products r (D.W q) (D.Z q) := by
    intro i j b g
    obtain ⟨t,y⟩ := types i j b g
    obtain ⟨x,_,u,v⟩ := m i y
    obtain ⟨_,z,a,c⟩ := m j (by rwa [←t])
    have h := areas.2.2 i
    have l := areas.2.2 j
    simp only [diag,Support.raw,u,v,a,c] at h l
    exact ⟨x,z,by grind⟩
  obtain ⟨l,h⟩ := rankCriterion idemp q e
  refine ⟨C.restrict l,?_⟩
  intro b i j g
  obtain ⟨w,z⟩ := h (fun f => b (C.restrict f))
  by_cases y : i=j
  · rw [y]
  rw [(types i j g y).1,w i j g,z i j g]
#print axioms matrixCriterion
end Frames39.Grouping
