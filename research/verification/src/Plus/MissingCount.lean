import Plus.MissingRim
open Poly Lean.Grind
namespace Shapes10
set_option maxHeartbeats 1300000
variable {R : Type} [CommSemiring R]

noncomputable def shortFlag (r : Rim R) : Bool := by
  classical
  exact decide (Gap r)
noncomputable def otherFlag (r : Rim R) : Bool := by
  classical
  exact decide (¬Integral r)
noncomputable def counted (r : Rim R) : Bool := by
  classical
  exact decide (Gap r ∧ Integral r)
noncomputable def F (xs : List (Rim R)) := xs.countP shortFlag
noncomputable def K (xs : List (Rim R)) := xs.countP otherFlag

variable {xs ys : List (Rim R)} {A N Δ : Nat}

theorem discard {α : Type} (w : α → Bool) {us vs : List α} (t : us.Sublist vs) :
    vs.countP w+us.length≤us.countP w+vs.length := by
  induction t with
  | slnil => simp
  | cons x _ ih =>
    rw [List.countP_cons,List.length_cons];split <;> omega
  | cons₂ x _ ih =>
    rw [List.countP_cons,List.countP_cons,List.length_cons,List.length_cons];omega

theorem tally (xs : List (Rim R)) : F xs≤K xs+xs.countP counted := by
  classical
  unfold F K
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons,List.countP_cons,List.countP_cons]
    have g : (if shortFlag x=true then 1 else 0)≤
        (if otherFlag x=true then 1 else 0)+(if counted x=true then 1 else 0) := by
      by_cases p : Gap x <;> by_cases h : Integral x <;> simp [shortFlag,otherFlag,counted,p,h]
    omega

variable [IsCharP R 0]

def RimLabel (A : Nat) (r : Rim R) (l : Label (2*N)) :=
  ∃ p, Identifies A p l ∧ image (edges p)=r

omit [IsCharP R 0] in
theorem rimRead {r s : Rim R} {l : Label (2*N)} (a : RimLabel A r l) (b : RimLabel A s l) :
    Same r s := by
  obtain ⟨p,t,rfl⟩ := a
  obtain ⟨q,u,rfl⟩ := b
  exact edgeCong (oneShape t u)

theorem exceptional (h : A≤N^2) (ok : ∀ r∈xs,Tile A r)
    (d : xs.Pairwise (fun p q => ¬Same p q)) : xs.countP counted≤Limit N := by
  classical
  rw [List.countP_eq_length_filter,show Limit N=3*(2*N)*(span (2*N))^2 by unfold Limit G;grind]
  apply byLabels (room (2*N)) (RimLabel A) (fun _ _ _ a b => rimRead a b) _ (d.filter counted)
  intro r m
  obtain ⟨t,g⟩ := List.mem_filter.mp m
  have y : Gap r ∧ Integral r := of_decide_eq_true g
  obtain ⟨p,o,e,a,b⟩ := integralTile (ok r t) y.1 y.2
  obtain ⟨l,u⟩ := tagShape o e a h
  exact ⟨l,p,u,b⟩

/-- Choose an ordered sublist of pairwise different representatives.
    Even a nonmaximal choice works with its corresponding deficit. -/
theorem nonhex (h : A≤N^2) (ok : ∀ r∈xs,Tile A r)
    (sub : ys.Sublist xs) (d : ys.Pairwise (fun p q => ¬Same p q))
    (e : xs.length=ys.length+Δ) : F xs≤K xs+Δ+Limit N := by
  have l := exceptional h (fun r m => ok r (sub.subset m)) d
  have z := discard (shortFlag (R:=R)) sub
  have k := List.Sublist.countP_le (p:=otherFlag) sub
  have a := tally ys
  unfold F K at *
  omega
end Shapes10
