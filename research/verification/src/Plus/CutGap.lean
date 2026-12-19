import Plus.CutFixed
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
namespace Cut20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}

variable (B : Bands p s k ps C D L R)
include B

theorem cornerTotal (x z : Int) : agg (corner x z) ps=corner x z (hex s) := by
  have f (L : List Box) : agg (corner x z) L=mass (above x z) L+
      mass (below (x-1) (z-1)) L-mass (below (x-1) z) L-mass (above x (z-1)) L := by
    induction L with
    | nil => rfl
    | cons q L ih => simp only [agg,mass,corner] at ih ⊢;omega
  rw [f,B.g.cover,B.g.cover,B.g.cover,B.g.cover];rfl


instance (ps : List Box) (s L R x z : Int) : Decidable (safe ps s L R x z) := by
  unfold safe mid;infer_instance
def layer' (s L R : Int) (ps : List Box) (q : Box) :=
  decide (still q ∧ ¬safe ps s L R q.a q.e)
def away' (s L R : Int) (ps : List Box) := ps.filter (layer' s L R ps)

theorem cornerCancel (v : ¬Reg p s (z-x)) :
    agg (stamp x z) (away' s L R ps)=0 := by
  have f (q : Box) (m : q∈ps) :
      (if layer' s L R ps q then stamp x z q else 0)=
        (if safe ps s L R x z then 0 else corner x z q) := by
    by_cases i : moves q
    · have a := (regular B.toData).2.2 _ m i
      have b : ¬still q := fun h => (separate (B.g.ok _ m)).2 h i
      have j := noTurn i (x:=x) (z:=z) (by intro e;rw [e] at v;exact v a.1)
        (by intro e;rw [e] at v;exact v a.2)
      simp [layer',b,j]
    have y : corner x z q≠0 → (safe ps s L R x z ↔ safe ps s L R q.a q.e) :=
      fun h => same B m i (contactPoint h)
    rcases other B.g B.e m i with h|rfl|rfl
    · rw [←printRect (B.g.ok _ m) h];simp [layer',h];grind
    · have r := (ends B).1;simp [layer',r];grind
    · have r := (ends B).2;simp [layer',r];grind
  have j (K : List Box) (u : ∀ q∈K,q∈ps) :
      agg (stamp x z) (K.filter (layer' s L R ps))=
      if safe ps s L R x z then 0 else agg (corner x z) K := by
    induction K with
    | nil => simp [agg]
    | cons q K ih =>
      rw [List.forall_mem_cons] at u
      have b := f q u.1
      rw [List.filter_cons]
      split <;> simp only [agg,ih u.2] <;> grind
  unfold away';rw [j ps (fun _ h => h),cornerTotal B,noFrame B.g.side v];simp
theorem budgetReg : O p (total (away' s L R ps) (cost (square s))) := by
  classical
  let v := fun x z => if Reg p s (z-x) then (0:Rat) else square s x z
  have h := sumCostZero (away' s L R ps) v (by
    intro i j d
    exact cornerCancel B (by intro u;exact d (if_pos u)))
  have e (i j : Int) : O p (square s i j-v i j) := by
    by_cases o : Reg p s (j-i)
    · unfold v;rw [if_pos o]
      exact (O.sq o).change (by unfold square;grind)
    unfold v;rw [if_neg o];exact (O.zero p).change (by grind)
  let K := away' s L R ps
  have b : O p (total K (fun q => cost (square s) q-cost v q)) := by
    apply O.totalList
    intro q _
    apply ((((e q.a q.e).add (e q.b q.f)).sub (e q.a q.f)).sub (e q.b q.e)).change
    unfold cost;grind
  rw [minus] at b;unfold K at b;rw [h] at b;exact b.change (by grind)

theorem budgetCount (K : List Box) (d : ∀ q∈K,q∈ps ∧ still q) :
    (p:Rat)*total K (cost (square s))= -6*K.length := by
  induction K with
  | nil => simp [nil]
  | cons q K ih =>
    rw [List.forall_mem_cons] at d
    have f := ih d.2
    have h := normalizedArea B.g d.1.1
    rw [cons,areaCost d.1.2,List.length_cons,Rat.natCast_add];grind

theorem closedGaps : away' s L R ps=[] := by
  let K := away' s L R ps
  have a : K.length<p := by
    rw [←B.g.count]
    exact loseOne _ _ (inPair B.e).1 (by simp [layer',(ends B).1])
  have b := budgetCount B K (by
    intro q m
    have r := List.mem_filter.mp m
    exact ⟨r.1,(of_decide_eq_true r.2).1⟩)
  have h : tiny p ((6*K.length:Nat):Rat) := by
    apply (tiny.of (budgetReg B).neg).change
    rw [Rat.natCast_mul];unfold K at b ⊢;grind
  have j := (Junction.cop B.l.prime (Junction.nondiv (n:=6) (by decide)
    (by have := B.l.lower;omega))).dvd_of_dvd_mul_left h.divides
  have c : K.length=0 := by
    by_cases r : 0<K.length
    · exact False.elim (Junction.nondiv r a j)
    omega
  exact List.length_eq_zero_iff.mp c

theorem safeAll (m : q∈ps) (v : ¬moves q) :
    safe ps s L R q.a q.e := by
  rcases other B.g B.e m v with i|rfl|rfl
  · by_cases u : safe ps s L R q.a q.e
    · exact u
    have b : q∈away' s L R ps := List.mem_filter.mpr ⟨m,decide_eq_true ⟨i,u⟩⟩
    rw [closedGaps B] at b;contradiction
  · exact (ends B).1
  exact (ends B).2


end Cut20
