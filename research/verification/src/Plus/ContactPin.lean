import Plus.ContactSum
open Poly
namespace ContactOrder
set_option maxHeartbeats 1500000

/-- The order lists a tile and two nonparallel normals on which it can
be anchored to the frame or to tiles occurring later in the list. -/
structure Step where
  i : Nat
  d : Normal
  e : Normal
deriving Repr

def anchored (s : Seam) (L : List Nat) (i : Nat) (d : Normal) :=
  match s.mate with
  | none => s.i=i ∧ s.d=d
  | some j => (s.i=i ∧ s.d=d ∧ j∈L) ∨ (j=i ∧ opp s.d=d ∧ s.i∈L)
instance (s : Seam) (L : List Nat) (i : Nat) (d : Normal) : Decidable (anchored s L i d) := by
  unfold anchored;cases s.mate <;> infer_instance

def forced (es : List Seam) (L : List Nat) (i : Nat) (d : Normal) :=
  es.any fun s => decide (anchored s L i d)

def checkOrder (es : List Seam) (n : Nat) : List Step → Bool
  | [] => true
  | t::ts =>
    let L := ts.map Step.i
    decide (t.i<n ∧ dir t.d≠dir t.e) && forced es L t.i t.d &&
      forced es L t.i t.e && checkOrder es n ts

theorem anchor {F : Field6} {es : List Seam} {L : List Nat} {i : Nat} {d : Normal}
    (z : ∀ a∈es,a.diff F=0) (u : ∀ j∈L, ∀ b,F j b=0)
    (h : forced es L i d=true) : F i d=0 := by
  obtain ⟨a,v,w⟩ := List.any_eq_true.mp h
  have t := of_decide_eq_true w
  have g := z a v
  unfold anchored at t
  unfold Seam.diff at g
  cases m : a.mate with
  | none =>
    simp only [m] at t g
    obtain ⟨rfl,rfl⟩ := t
    omega
  | some j =>
    simp only [m] at t g
    rcases t with ⟨rfl,rfl,p⟩|⟨rfl,rfl,p⟩
    · have := u j p (opp a.d);omega
    have := u a.i p a.d;omega

theorem fixOrder {F : Field6} {es : List Seam} {n : Nat} {ts : List Step}
    (z : ∀ a∈es,a.diff F=0)
    (u : ∀ j∈List.range n,translation (F j))
    (h : checkOrder es n ts=true) : ∀ j∈ts.map Step.i,∀ b,F j b=0 := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [checkOrder,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨l,g⟩,d⟩,e⟩,w⟩ := h
    have v := ih w
    rw [List.map_cons,List.forall_mem_cons]
    exact ⟨twoNormals (u t.i (List.mem_range.mpr l)) g (anchor z v d) (anchor z v e),v⟩

structure Plan where
  seams : List Seam
  order : List Step

def Plan.pins (P : Plan) (n : Nat) :=
  checkOrder P.seams n P.order &&
    (List.range n).all fun i => decide (i∈P.order.map Step.i)

theorem pin {P : Plan} {F : Field6} {n : Nat} (p : P.pins n=true)
    (h : ∀ e∈P.seams,e.safe n)
    (q : ∀ e∈P.seams,e.diff F≤0)
    (r : ∀ i∈List.range n, 0≤dot6 (account P.seams i) (F i) ∧
      (dot6 (account P.seams i) (F i)=0 → translation (F i))) :
    ∀ i∈List.range n,∀ d,F i d=0 := by
  obtain ⟨a,b⟩ := strictBalance _ _ _ h q fun i k => (r i k).1
  obtain ⟨l,t⟩ := Bool.and_eq_true_iff.mp p
  have w := fixOrder b (fun i k => (r i k).2 (a i k)) l
  exact fun i k => w i (of_decide_eq_true (List.all_eq_true.mp t i k))

end ContactOrder
