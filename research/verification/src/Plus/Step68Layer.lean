import Plus.Step68Residues
open Poly Contact Cut68
namespace Layer68
set_option maxHeartbeats 1200000
variable {E V : Type}
variable (q : Nat) (l : List E) (s t : E → V) (z : V → Rat) (r : V)
def drop (e : E) := z (s e)-z (t e)

-- z is already divided by the layer scale. A component is maximal
-- reachability through the edges at or above this level, in either direction.
inductive Reach : V → Prop
  | root : Reach r
  | next (e : E) : e∈l → O q (drop s t z e) → Reach (s e) → Reach (t e)
  | prev (e : E) : e∈l → O q (drop s t z e) → Reach (t e) → Reach (s e)

open Classical in
noncomputable def phi (v : V) := if Reach q l s t z r v then rep q (z v-z r) else 0
def survives (e : E) := Reach q l s t z r (s e) ∧ O q (drop s t z e) ∧
  ¬small q (drop s t z e)
open Classical in
noncomputable def amount (c : E → Int) (e : E) : Int :=
  if survives q l s t z r e then c e else 0

variable {q l s t z r} {v : V} {e : E}
theorem within (h : Reach q l s t z r v) : O q (z v-z r) := by
  induction h with
  | root => exact (O.zero q).change (by grind)
  | next e _ u _ ih => unfold drop at u;exact (ih.sub u).change (by grind)
  | prev e _ u _ ih => unfold drop at u;exact (ih.add u).change (by grind)

theorem regular (q : Nat) (l : List E) (s t : E → V) (z : V → Rat) (r v : V) :
    O q (phi q l s t z r v) := by
  unfold phi;split
  · rename_i h
    exact ((close q (z v-z r)).reg.add (within h)).change (by grind)
  exact O.zero q

theorem edge (hp : IsPrime q) (m : e∈l) (r : V) {w : E → Rat} {c : E → Int}
    (prod : drop s t z e * w e=c e) :
    small q (w e*(phi q l s t z r (s e)-phi q l s t z r (t e)) -
      amount q l s t z r c e) := by
  have b : O q (drop s t z e*w e) := prod.symm ▸ O.integer q (c e)
  by_cases h : O q (drop s t z e)
  · by_cases u : Reach q l s t z r (s e)
    · have v := Reach.next e m h u
      unfold phi
      rw [if_pos u,if_pos v]
      by_cases g : small q (drop s t z e)
      · have f : ¬survives q l s t z r e := fun k => k.2.2 g
        have i := collapse (q:=q) (x:=z (s e)-z r) (y:=z (t e)-z r)
          (g.change (by unfold drop;grind))
        unfold amount;rw [if_neg f,i]
        exact (zero q).change (by grind)
      have o : O q (w e) := by
        by_cases k : O q (w e)
        · exact k
        exact False.elim (g (largeTimes hp k (b.change (by grind))))
      have a := ((close q (z (s e)-z r)).sub (close q (z (t e)-z r))).mul o
      unfold amount
      rw [if_pos (show survives q l s t z r e from ⟨u,h,g⟩)]
      unfold drop at prod
      exact a.change (by grind)
    have v : ¬Reach q l s t z r (t e) := fun k => u (.prev e m h k)
    have f : ¬survives q l s t z r e := fun k => u k.1
    unfold phi amount;rw [if_neg u,if_neg v,if_neg f]
    exact (zero q).change (by grind)
  have f : ¬survives q l s t z r e := fun k => h k.2.1
  unfold amount;rw [if_neg f]
  exact ((largeTimes hp h b).mul ((regular q l s t z r (s e)).sub
    (regular q l s t z r (t e)))).change (by grind)

def weight (l : List E) (f : E → Int) : Int := (l.map f).sum
theorem cast (l : List E) (f : E → Int) : (weight l f : Rat) = tot l (fun i => (f i : Rat)) := by
  induction l with
  | nil => simp [weight]
  | cons j l ih =>
    rw [add];unfold weight at *;rw [List.map_cons,List.sum_cons,Rat.intCast_add,ih]

theorem perComponent [DecidableEq V] (hp : IsPrime q) (r : V) {w : E → Rat} {c : E → Int}
    (bal : ∀ v, flow s t w l v=0)
    (prod : ∀ e∈l, drop s t z e*w e=c e) :
    (q:Int) ∣ weight l (amount q l s t z r c) := by
  apply small.integer
  rw [cast]
  have h := sumSmall (l:=l) (f:=fun e => w e*(phi q l s t z r (s e)-phi q l s t z r (t e)) -
    amount q l s t z r c e) (fun i m => edge hp m r (prod i m))
  rw [diff l (fun e => w e*(phi q l s t z r (s e)-phi q l s t z r (t e)))
      (fun i => (amount q l s t z r c i:Rat))] at h
  have a := conserve s t w l (phi q l s t z r) (fun v _ => bal v)
  unfold test at a
  rw [a] at h
  exact h.neg.change (by grind)

open Classical in
theorem layerCount [DecidableEq V] [DecidableEq E] (hp : IsPrime q)
    (r : V) (j : E) (n : Nat) (omitReturn : j∉l) {w : E → Rat}
    (bal : ∀ v, flow s t w (j::l) v=0) (ret : drop s t z j*w j= -(n:Rat))
    (ordinary : ∀ e∈l, drop s t z e*w e=1) :
    (q:Int) ∣ ((l.filter (fun e => decide (survives q (j::l) s t z r e))).length:Int) -
      (if survives q (j::l) s t z r j then (n:Int) else 0) := by
  let c : E → Int := fun e => if e=j then -(n:Int) else 1
  have p : ∀ e∈j::l, drop s t z e*w e=c e := by
    intro e m;unfold c
    rcases List.mem_cons.mp m with h|h
    · subst e;rw [if_pos rfl,Rat.intCast_neg,Rat.intCast_natCast,ret]
    rw [if_neg (show e≠j by grind),ordinary e h];rfl
  have d := perComponent hp r bal p
  let k := survives q (j::l) s t z r
  have count (u : List E) (a : j∉u) :
      weight u (amount q (j::l) s t z r c)=(u.filter (fun e => decide (k e))).length := by
    induction u with
    | nil => simp [weight]
    | cons i u ih =>
      rw [List.mem_cons,not_or] at a
      unfold weight at *
      rw [List.map_cons,List.sum_cons,ih a.2,List.filter_cons]
      unfold amount c k
      rw [if_neg (Ne.symm a.1)]
      split <;> simp [*] <;> omega
  have e := count l omitReturn
  unfold weight at d e;rw [List.map_cons,List.sum_cons,e] at d
  unfold amount c k at *
  rw [if_pos rfl] at d
  rw [Int.add_comm] at d
  by_cases u : survives q (j::l) s t z r j
  · rw [if_pos u,Int.sub_eq_add_neg];rw [if_pos u] at d;exact d
  rw [if_neg u,Int.sub_zero];rw [if_neg u,Int.add_zero] at d;exact d
end Layer68
