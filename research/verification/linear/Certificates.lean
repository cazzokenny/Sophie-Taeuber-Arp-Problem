import MixedCuts
open Search74 Turn73 System75 Polygon72 Rebuild77
namespace Linear78
set_option maxHeartbeats 1800000

variable {s : Int} {n r k i a b : Nat} {P : Positions} {X : Table}
variable {p : Proof} {j : Step} {l : Line}

def Ready (s : Int) (r k : Nat) (P : Positions) :=
  test s r P=true ∧ ∀i,i<k → ∃x,ModelRows k x (Bvec s P i)

theorem pairResult {S : List Site} {f : Site → Site → Line}
    (h : pair S a b f=some l) :
    ∃x y,S[a]?=some x ∧ S[b]?=some y ∧ reversePair x.1 y.1=true ∧ f x y=l := by
  unfold pair at h
  split at h
  · split at h
    · exact ⟨_,_,by assumption,by assumption,by assumption,Option.some.inj h⟩
    contradiction
  contradiction

theorem givenSome {α : Type} {a b : α} {p : Prop} [Decidable p] :
    (if p then some a else none)=some b ↔ p ∧ a=b := by
  split <;> simp_all

theorem safe (z : 0<s) (g : Ready s r k P)
    (h : read r k (P.map Prod.fst) (sites (P.map Prod.fst)) j=some l) :
    Holds s (coords P) l := by
  obtain ⟨t,b0⟩ := g
  cases j with
  | inside j d =>
    simp only [read,givenSome,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
    obtain ⟨⟨a,b⟩,rfl⟩ := h
    exact capValid t a b
  | length a b =>
    obtain ⟨x,y,e,f,u,rfl⟩ := pairResult (by exact h :
      pair _ a b (fun x y => ⟨seg x y,1⟩)=_)
    exact (segmentValid t e f u).1
  | equation a b w =>
    obtain ⟨x,y,e,f,u,rfl⟩ := pairResult (by exact h :
      pair _ a b (fun x y => ⟨diff x y w,0⟩)=_)
    exact Int.le_of_eq ((segmentValid t e f u).2 w).symm
  | rim i =>
    simp only [read,givenSome] at h
    obtain ⟨a,rfl⟩ := h
    exact arcValid t a
  | width i d =>
    simp only [read,givenSome] at h
    obtain ⟨⟨a,b⟩,rfl⟩ := h
    obtain ⟨x,m⟩ := b0 i a
    exact spanValid z m b
  | cut i q v w =>
    simp only [read,givenSome,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨a,b⟩,rfl⟩ := h
    obtain ⟨x,m⟩ := b0 i a
    exact tangentValid z m b

theorem safeSum (z : 0<s) (g : Ready s r k P)
    (h : combine r k (P.map Prod.fst) (sites (P.map Prod.fst)) p=some l) :
    Holds s (coords P) l := by
  induction p generalizing l with
  | nil =>
    simp only [combine,Option.some.injEq] at h
    subst l;exact holdsZero s _
  | cons pair0 ps ih =>
    obtain ⟨v,j⟩ := pair0
    rw [combine] at h
    split at h
    · obtain rfl := Option.some.inj h
      exact positiveSum (Int.natCast_nonneg v) (safe z g (by assumption)) (ih (by assumption))
    contradiction

theorem reject (u : Range n s) (e : verify n r k X p=true) : ¬Feasible s r k X := by
  rintro ⟨P,rfl,t,m⟩
  unfold verify at e
  split at e
  · contradiction
  exact impossible u (interior u.1 t) (safeSum u.1 ⟨t,m⟩ (by assumption)) e

theorem retain (u : Range n s) (e : Possible s r k X) (p : Proof) :
    verify n r k X p=false := by
  exact Bool.eq_false_iff.mpr fun h => reject u h (forget e)

/-- Omitted or invalid certificates retain their input. -/
def remaining (n r k : Nat) : List Table → List Proof → List Table
  | xs,[] => xs
  | [],_ => []
  | x::xs,p::ps => if verify n r k x p then remaining n r k xs ps
      else x::remaining n r k xs ps

theorem remainder {T : List Table} (u : Range n s) (e : Possible s r k X)
    (m : X∈T) (ps : List Proof) : X∈remaining n r k T ps := by
  induction ps generalizing T with
  | nil => simpa [remaining]
  | cons q ps ih =>
    cases T with
    | nil => contradiction
    | cons y ys =>
      rcases List.mem_cons.mp m with rfl|a
      · rw [remaining,retain u e q];simp
      rw [remaining];split
      · exact ih a
      exact List.mem_cons_of_mem _ (ih a)

abbrev Assignment := Nat → MapWords → MapWords × Arc × List Proof

def After (s : Int) (n k : Nat) (keep : Table → Prop) (f : Assignment) :=
  ∀r,4≤r → r≤k → ∀ws∈candidates r k,
    let plan := f r ws
    plan.1.Perm ws ∧ ∀X∈remaining n r k (fast r k plan.2.1 plan.1) plan.2.2,Possible s r k X → keep X

theorem discharge {keep : Table → Prop} {f : Assignment} (u : Range n s)
    (h : After s n k keep f) : Remaining s k keep := by
  intro r a b ws l
  obtain ⟨v,c⟩ := h r a b ws l
  refine ⟨_,v,(f r ws).2.1,?_⟩
  intro X m e
  exact c _ (remainder u e m _) e

theorem smaller {f : Assignment} (j : k=7 ∨ k=8)
    (h : ∀s,0<s → After s 0 k (fun _ => False) f) : ¬Poly.Attainable k :=
  smallOrders j (fun _ a => discharge ⟨a,Or.inl rfl⟩ (h _ a))

theorem ninth {f : Assignment} (h : ∀s : Nat,0<s → 3∣s → s≤504 →
    After s 504 9 (Transfer76.Matches 9) f) : FinalCheck := by
  intro s z m l
  exact discharge ⟨by omega,Or.inr (by omega)⟩ (h s z m l)

#print axioms reject
#print axioms smaller
#print axioms ninth
end Linear78
