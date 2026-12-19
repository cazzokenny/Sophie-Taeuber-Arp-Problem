import Plus.Work69Straight
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Dual69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Weave
variable {e r : Net45.Edge} {p' q' : Box}

theorem turns (d : D) : B v (rev d)=A v (nxt (nxt d)) ∧ B v (nxt d)=A v d := by
  cases d <;> exact ⟨rfl,rfl⟩

theorem continueAt (g : Division (hex s) ps) (m : p∈ps) (n : q∈ps)
    (h : ¬Stop s ps v) (u : cuts (hex s) ps v d)
    (t : Flanks q p v (rev d)) : Flanks p q v d := by
  have z : Deep (hex s) v := Classical.byContradiction (fun k => h (.inl k))
  have f (i : D) (a : i≠d) (b : i≠rev d) : gate ps v i := by
    apply Classical.byContradiction
    exact fun n => (onlyDir g h u (i:=i) ⟨allGates z i,n⟩).elim a b
  have hop (l : Box) (o : l∈ps) (j : D) (y : j=d ∨ j=rev d) :
      l.has (A v (nxt j)) ↔ l.has (A v j) := by
    rw [←(turns (v:=v) j).2]
    apply shutBoth g.localGate (g.closed o)
    apply f <;> rcases y with hj|hj <;> subst j <;> cases d <;> decide
  have fwd (l : Box) (o : l∈ps) (j : D) (y : j=d ∨ j=rev d) :
      l.has (A v (nxt (nxt j))) ↔ l.has (A v j) := by
    refine Iff.trans ?_ (hop l o j y)
    rw [←(turns (v:=v) (nxt j)).2]
    apply shutBoth g.localGate (g.closed o)
    apply f <;> rcases y with hj|hj <;> subst j <;> cases d <;> decide
  refine ⟨(fwd p m d (.inl rfl)).mp (by rw [←(turns d).1];exact t.2),?_⟩
  exact (fwd q n (rev d) (.inr rfl)).mpr t.1

theorem travelPair (g : Division (hex s) ps) (m : p∈ps) (n : q∈ps)
    (h : Rail s ps v d w) (t : Flanks p q v d)
    (f : ahead v d x) (i : toward x d w) : Flanks p q x d := by
  have walk (l : Nat) (y : V) (l0 : l=orderAlong d y-orderAlong d v)
      (a : ahead v d y) (b : toward y d w) : Flanks p q y d := by
    induction l generalizing y with
    | zero =>
      rcases a with rfl|k
      · exact t
      have := increases k;omega
    | succ l ih =>
      rcases a with rfl|k
      · exact t
      have u : ahead v d (step y (rev d)) := by
        rcases afterStep (backward k) with e|e
        · exact .inl e.symm
        exact .inr (by have := backward e;rw [flipDir] at this;exact this)
      have r : toward (step y (rev d)) d y := by
        have := backward (Weave.along y (rev d));rw [flipDir] at this;exact this
      have e : (l:Int)=orderAlong d (step y (rev d))-orderAlong d v := by
        cases d <;> simp only [orderAlong,step,rev] at * <;> omega
      have j := (ih _ e u (Weave.advance r (.inr b))).flip
      rw [show step (step y (rev d)) d=y by cases d <;> simp [step,rev]] at j
      exact continueAt g m n (h.quiet _ k b) (h.cut _ (.inr k) b) j
  have z : orderAlong d v ≤ orderAlong d x := by
    rcases f with rfl|k
    · exact Int.le_refl _
    exact Int.le_of_lt (increases k)
  exact walk (orderAlong d x-orderAlong d v).toNat _ (by omega) f i

end Dual69
