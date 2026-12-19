import Plus.StepVizPerp
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

variable {I J K : Type} [Field K]
variable {F : List (Form I K)} {D : J → Form I K} {b : Nat}

theorem preserve (A : Metric I K) (s : List I) (d : s.Nodup) (all : ∀ i,i∈s)
    (l : Rows F) (k : ∀ j,Linear (D j)) (size : F.length+2*b≤s.length)
    (nondeg : ∀ x,Null F x → (∀ y,Null F y → A.B x y=0) → ∀ i,x i=0)
    (iso : ∀ x y,Killed D x → Killed D y → A.B x y=0) (g : ¬RankAtLeast F D (b+1))
    {x z : Vec I K} (w : Killed D x) (u : Null F (plus x (-1) z))
    (p : ∀ y,Null F y → A.B z y=0) : Killed D z := by
  obtain ⟨L,r,a,h⟩ := constraints l k g
  have i (v) (t : Null (F++L) v) := (h v (Null.append.mp t).1).mp (Null.append.mp t).2
  have m : Null (F++L) (plus x (-1) z) := by
    refine A.perfect s d all l r nondeg (by omega) ?_ _ u ?_
    · exact fun y v hy hv => iso _ _ (i _ hy) (i _ hv)
    intro y v
    exact (A.left y x z (-1)).trans (by
      dsimp only;rw [iso _ _ w (i _ v),p y (Null.append.mp v).1];grind)
  intro j
  have t := (h _ u).mp (Null.append.mp m).2 j
  rw [k j x z (-1),w j] at t;grind

variable {U : Type}
def total (L : List U) (v : U → K) := (L.map v).sum

theorem addSum (L : List U) (v w : U → K) :
    total L (fun x => v x+w x)=total L v+total L w := by
  induction L with
  | nil => simp [total];grind
  | cons a L ih => simp only [total,List.map_cons,List.sum_cons] at *;grind

theorem mulSum (L : List U) (c : K) (v : U → K) :
    total L (fun x => c*v x)=c*total L v := by
  induction L with
  | nil => simp [total];grind
  | cons a L ih => simp only [total,List.map_cons,List.sum_cons] at *;grind

theorem sumEq (L : List U) {v w : U → K} (h : ∀ i∈L,v i=w i) :
    total L v=total L w := by unfold total;rw [List.map_congr_left h]

theorem sumZero (L : List U) {v : U → K} (h : ∀ i∈L,v i=0) :
    total L v=0 := by
  induction L with
  | nil => simp [total]
  | cons a L ih =>
    have t := ih (fun i w => h _ (by simp [w]))
    simp only [total,List.map_cons,List.sum_cons] at t ⊢
    rw [h a (by simp),t];grind

theorem crossSum (L : List I) (M : List U) (f : I → U → K) :
    total L (fun i => total M (f i))=total M (fun j => total L (fun i => f i j)) := by
  induction L with
  | nil =>
    simp only [total,List.map_nil,List.sum_nil]
    exact (sumZero M (v:=fun _ => (0:K)) (by simp)).symm
  | cons a L ih =>
    change total M (f a)+total L (fun i => total M (f i))=_
    rw [ih,←addSum]
    apply sumEq;intro i _;simp [total]

theorem oneSum [DecidableEq U] {L : List U} (n : L.Nodup) {a : U} (l : a∈L) (v : U → K) :
    total L (fun i => if i=a then v i else 0)=v a := by
  induction L with
  | nil => simp at l
  | cons b L ih =>
    obtain ⟨g,h⟩ := List.nodup_cons.mp n
    change (if b=a then v b else 0)+total L (fun i => if i=a then v i else 0)=_
    by_cases e : b=a
    · subst b
      rw [sumZero L (by intro i t;have : i≠a := by intro r;exact g (r ▸ t)
                        simp [this])];simp;grind
    rw [if_neg e,ih h ((List.mem_cons.mp l).resolve_left (Ne.symm e))];grind
end Frame09
