import Plus.StepVizGrouping
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

variable {K : Type} [Field K]

def Large (K : Type) [Field K] := ∀ n : Nat, 0<n → n≤24 → (n:K)≠0

theorem bigChar (K : Type) [Field K] (q : Nat) [IsCharP K q] (l : q=0 ∨ 24<q) :
    Large K := by
  intro n a b
  rw [Ne,IsCharP.natCast_eq_zero_iff q]
  rcases l with rfl|g
  · simp;omega
  rw [Nat.mod_eq_of_lt (by omega)];omega

namespace Grouping
variable (G : Grouping)

theorem oneOuter : G.r 0=0 := (G.outer 0).mpr rfl

theorem size : G.refs.length=G.count+1 := by
  have := List.length_pos_of_mem ((G.inRefs 0).mpr G.oneOuter)
  unfold count;omega

theorem block (a : Face) (u : a∈G.refs) :
    0<(G.members a).length ∧ (G.members a).length≤24 := by
  have k := (G.inRefs a).mp u
  have t := List.length_pos_of_mem ((G.inMembers a a).mpr k)
  refine ⟨t,?_⟩
  have w : ∃ i : Face,G.r i≠a := by
    by_cases e : a=0
    · exact ⟨1,by rw [e,Ne,G.outer];decide⟩
    exact ⟨0,by rw [G.oneOuter];exact Ne.symm e⟩
  obtain ⟨i,h⟩ := w
  have s : (G.members a).Sublist faces := List.filter_sublist
  have m : faces.length=25 := by decide
  have l := s.length_le
  by_cases b : (G.members a).length=faces.length
  · have z := s.eq_of_length b
    exact False.elim (h ((G.inMembers i a).mp (by rw [z];exact allFaces i)))
  omega

def row (a : Face) (b : Bool) (x : Board K) :=
  total (G.members a) (fun i => aligns G.swap x i b)
def tests (K : Type) [Field K] : List (Form Slot K) :=
  (G.refs.map fun a => G.row a false) ++ (G.refs.map fun a => G.row a true)

theorem rows (K : Type) [Field K] : Rows (G.tests K) := by
  have h (a b) : Linear (G.row (K:=K) a b) := by
    intro x y t;unfold row;rw [←mulSum,←addSum];rfl
  intro f v
  rcases List.mem_append.mp v with u|u <;> obtain ⟨a,_,rfl⟩ := List.mem_map.mp u <;> exact h _ _

theorem testsIff {x : Board K} : Null (G.tests K) x ↔ ∀ a∈G.refs,∀ b,G.row a b x=0 := by
  rw [tests,Null.append]
  constructor
  · intro h a v b
    cases b
    · exact h.1 _ (List.mem_map.mpr ⟨a,v,rfl⟩)
    exact h.2 _ (List.mem_map.mpr ⟨a,v,rfl⟩)
  intro h
  constructor <;> intro f v <;> obtain ⟨a,w,rfl⟩ := List.mem_map.mp v <;> exact h _ w _

def mean (x : Board K) (a : Face) (b : Bool) :=
  ((G.members a).length:K)⁻¹ * G.row a b x

def avg (x : Board K) : Board K := fun ⟨i,b⟩ => G.mean x (G.r i) (b ^^ G.swap i)

theorem reading (x : Board K) (i : Face) (b : Bool) :
    aligns G.swap (G.avg x) i b=G.mean x (G.r i) b := by
  dsimp only [aligns,avg];rw [Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem removes (w : Large K) (x : Board K) : Null (G.tests K) (plus x (-1) (G.avg x)) := by
  apply G.testsIff.mpr
  intro a u b
  have v := G.block a u
  have t : G.row a b (G.avg x)=G.row a b x := by
    unfold row
    calc
      _ = total (G.members a) (fun _ => G.mean x a b) := by
        apply sumEq;intro i j;rw [G.reading,(G.inMembers i a).mp j]
      _ = _ := by
        rw [totalConst];unfold mean;rw [←Semiring.mul_assoc,Field.mul_inv_cancel (w _ v.1 v.2)]
        unfold row;grind
  have l := G.rows K (G.row a b) (by
    cases b
    · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a,u,rfl⟩))
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨a,u,rfl⟩)))
  rw [l x (G.avg x) (-1),t];grind
end Grouping
end Frame09
