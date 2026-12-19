import Plus.RailCorners
open Poly Poly.Edge Contact Fork
open Two20
namespace Rail20
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z : Int} {ps : List Box} {q C D : Box}


def pins (q : Box) := [(q.a,q.e),(q.b,q.f),(q.a,q.f),(q.b,q.e)]
def cost (w : Int → Int → Rat) (q : Box) :=
  w q.a q.e+w q.b q.f-w q.a q.f-w q.b q.e

theorem charge (L : List Box) (w : Int → Int → Rat) (x z : Int) :
    total L (cost w)=
      total L (cost (fun i j => if i=x ∧ j=z then 0 else w i j))+
        (agg (stamp x z) L:Rat)*w x z := by
  let v := fun i j => if i=x ∧ j=z then (0:Rat) else w i j
  have f (a b : Int) : w a b=v a b+(hit x z a b:Rat)*w x z := by
    by_cases e : a=x ∧ b=z
    · simp [v,hit,e];grind
    simp [v,hit,e];grind
  change total L (cost w)=total L (cost v)+_
  induction L with
  | nil => simp [nil,agg];grind
  | cons q L ih =>
    rw [cons,cons,ih,agg,Rat.intCast_add]
    unfold cost stamp
    rw [f q.a q.e,f q.b q.f,f q.a q.f,f q.b q.e]
    simp only [Rat.intCast_sub,Rat.intCast_add];grind

theorem sumCostZero (L : List Box) (w : Int → Int → Rat)
    (d : ∀ i j,w i j≠0 → agg (stamp i j) L=0) : total L (cost w)=0 := by
  suffices r : ∀ T : List (Int×Int),∀ v : Int → Int → Rat,
      (∀ i j,v i j≠0 → agg (stamp i j) L=0) →
      (∀ i j,(i,j)∈L.flatMap pins → v i j≠0 → (i,j)∈T) → total L (cost v)=0 by
    exact r (L.flatMap pins) w d (fun _ _ m _ => m)
  intro T
  induction T with
  | nil =>
    intro v _ b
    have j (q : Box) (m : q∈L) : cost v q=0 := by
      have n (i j : Int) (g : (i,j)∈pins q) : v i j=0 := by
        by_cases a : v i j=0
        · exact a
        exact False.elim (List.not_mem_nil (b i j (List.mem_flatMap.mpr ⟨q,m,g⟩) a))
      unfold cost
      rw [n q.a q.e (by simp [pins]),n q.b q.f (by simp [pins]),
          n q.a q.f (by simp [pins]),n q.b q.e (by simp [pins])];grind
    have l (K : List Box) (a : ∀ q∈K,cost v q=0) : total K (cost v)=0 := by
      induction K with
      | nil => rfl
      | cons q K ih =>
        rw [List.forall_mem_cons] at a
        rw [cons,a.1,ih a.2];grind
    exact l L j
  | cons u T ih =>
    obtain ⟨x,z⟩ := u
    intro v a b
    rw [charge L v x z,ih]
    · by_cases k : v x z=0
      · simp [k];grind
      simp [a x z k];grind
    · intro i j e;apply a i j;split at e <;> grind
    intro i j m e;have b := b i j m
    simp only [List.mem_cons,Prod.mk.injEq] at b
    split at e <;> grind
end Rail20
