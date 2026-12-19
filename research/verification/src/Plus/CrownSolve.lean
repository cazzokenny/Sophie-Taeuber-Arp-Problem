import Plus.CrownFree
open Std Lean.Grind LinearProof
namespace Perim08
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {K : Type} [Field K]

def cut (s : List Nat) (u : Nat → K) := fun i => if i∈s then u i else 0

theorem cut_on (s : List Nat) (u : Nat → K) : onSet s (cut s u) :=
  fun _ h => if_neg h

theorem cut_lin (s : List Nat) : lin (cut (K:=K) s) := by
  intro u v c i
  simp only [cut,plus];split <;> grind

def Node.equation (v : Node) (q : Nat → K) := q v.pivot+q v.next+q v.diagonal=0

def fill : List Node → (Nat → K) → Nat → K
  | [],q => q
  | v::l,q => let x := fill l q
              fun i => if i=v.pivot then -(x v.next+x v.diagonal) else x i

theorem fill_lin (l : List Node) : lin (fill (K:=K) l) := by
  induction l with
  | nil => exact fun _ _ _ _ => rfl
  | cons v l ih =>
    intro a b c i
    simp only [fill,ih a b c];split <;> grind

theorem fill_free {l : List Node} (q : Nat → K) {i} (h : i∉pivotList l) :
    fill l q i=q i := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    change i∉v.pivot::pivotList l at h
    rw [List.mem_cons,_root_.not_or] at h
    simp only [fill,if_neg h.1,ih h.2]

theorem fill_solves {l : List Node} (e : Echelon l) (q : Nat → K) :
    ∀v∈l,v.equation (fill l q) := by
  induction l with
  | nil => simp
  | cons w l ih =>
    intro v m
    rcases List.mem_cons.mp m with rfl|m
    · have a := e.1 v List.mem_cons_self
      simp [Node.distinct,Node.slots] at a
      simp only [Node.equation,fill];grind
    have a := (List.pairwise_cons.mp e.2).1 v m
    have u := ih e.tail v m
    simp only [Node.slots,List.mem_cons,List.not_mem_nil] at a
    simp only [Node.equation,fill] at u ⊢;grind

theorem unique_tail {l : List Node} (e : Echelon l) (q r : Nat → K)
    (a : ∀v∈l,v.equation q) (b : ∀v∈l,v.equation r)
    (h : ∀i, i∉pivotList l → q i=r i) : q=r := by
  induction l generalizing r with
  | nil => exact funext fun i => h i (by simp [pivotList])
  | cons v l ih =>
    have u (w : Node) (m : w∈l) : v.pivot∉w.slots := (List.pairwise_cons.mp e.2).1 w m
    let t : Nat → K := fun i => if i=v.pivot then q i else r i
    have k : ∀w∈l,w.equation t := by
      intro w m
      have d := u w m
      have g := b w (List.mem_cons_of_mem _ m)
      simp only [Node.slots,List.mem_cons,List.not_mem_nil] at d
      simp only [Node.equation,t] at g ⊢;grind
    have f : q=t := ih e.tail t (fun w m => a w (List.mem_cons_of_mem _ m)) k (by
      intro i j;unfold t;split
      · rfl
      apply h
      change i∉v.pivot::pivotList l
      rw [List.mem_cons];grind)
    have dv := e.1 v (List.mem_cons_self)
    have aa := a v List.mem_cons_self
    have bb := b v List.mem_cons_self
    rw [f] at aa ⊢
    simp [Node.distinct,Node.slots] at dv
    simp only [t,Node.equation] at aa bb
    funext i;unfold t;split <;> grind
end Perim08
