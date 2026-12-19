import Plus.TwinTheorem
open Poly Poly.Edge Contact Fork
namespace Two20
set_option maxHeartbeats 3400000
set_option linter.unusedSectionVars false
variable {p : Nat} {x y z a b c d : Rat}

variable {F H : Figure} {s t : Row} {i : Axis}

/-- The class of r modulo the maximal ideal. -/
noncomputable def closeWeight (p : Nat) (r t : Rat) : Rat := by
  classical exact if tiny p (t-r) then t-r else 0

theorem smallWeight (p : Nat) (r t : Rat) : tiny p (closeWeight p r t) := by
  unfold closeWeight;split
  · assumption
  exact tiny.zero _

def inside (p : Nat) (r : Rat) (s : Row) := tiny p (s.hi-r) ∧ tiny p (s.lo-r)

theorem intervalIn (p : Nat) (r : Rat) (a : slab p s) (b : inside p r s) :
    (p:Rat)*score (closeWeight p r) s=3 := by
  simp only [score,closeWeight,if_pos b.1,if_pos b.2,a.1]
  have := a.2;unfold Row.h at this;grind

theorem intervalOut (l : Large p) (r : Rat) (a : slab p s) (b : ¬inside p r s) :
    tiny p (p*score (closeWeight p r) s) := by
  by_cases h : tiny p s.h
  · unfold Row.h at h
    have k : ¬tiny p (s.hi-r) := fun e => b ⟨e,(e.sub h).change (by grind)⟩
    have j : ¬tiny p (s.lo-r) := fun e => b ⟨(e.add h).change (by grind),e⟩
    simp only [score,closeWeight,if_neg k,if_neg j]
    exact (tiny.zero p).change (by grind)
  apply (((smallWeight p r s.hi).sub (smallWeight p r s.lo)).mul
     ((threeO _).mul (l.integralInv h))).change
  rw [←a.ident];unfold score;rw [a.1];grind

theorem insideCount (l : Large p) (r : Rat) (L : List Row) (a : ∀ z∈L,slab p z) :
    ∃ k : Nat, k≤L.length ∧ tiny p (p*total L (score (closeWeight p r))-3*k) ∧
      (k=L.length → ∀ z∈L,inside p r z) ∧ (k=0 → ∀ z∈L,¬inside p r z) := by
  induction L with
  | nil => exact ⟨0,by decide,(tiny.zero _).change (by simp [nil];grind),by simp,by simp⟩
  | cons z L ih =>
    rw [List.forall_mem_cons] at a
    obtain ⟨k,c,d,e,f⟩ := ih a.2
    by_cases u : inside p r z
    · refine ⟨k+1,by rw [List.length_cons];omega,d.change ?_,?_,by omega⟩
      · have := intervalIn p r a.1 u
        rw [cons,Rat.natCast_add,Rat.natCast_ofNat];grind
      intro n;rw [List.length_cons] at n
      exact List.forall_mem_cons.mpr ⟨u,e (by omega)⟩
    refine ⟨k,by rw [List.length_cons];omega,(d.add (intervalOut l r a.1 u)).change ?_,?_,?_⟩
    · rw [cons];grind
    · rw [List.length_cons];omega
    exact fun h => List.forall_mem_cons.mpr ⟨u,f h⟩

/-- Only one direction is needed. The two exceptional rows have a point
support on opposite sides, and their other lengths coincide. -/
structure Parallel (p : Nat) (T B c : Rat) (L : List Row) : Prop where
  slabs : ∀ z∈L,slab p z
  count : L.length<p
  flux : ∀ w : Rat → Rat, (w T-w B)*c+total L (score w)=w 1-w (-1)

variable {T B r : Rat} {L : List Row}

theorem Parallel.total (h : Parallel p T B c L) :
    (p:Rat)*total L (score id)=3*L.length := by
  have a := h.slabs
  clear h
  induction L with
  | nil => simp [nil]
  | cons z L ih =>
    rw [List.forall_mem_cons] at a
    have := ih a.2;have e := a.1.2
    rw [cons,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]
    have f : score id z=z.u*z.h := by simp only [score,id,a.1.1,Row.h];grind
    rw [f];grind

theorem Parallel.distance (h : Parallel p T B c L) :
    (p*c)*(T-B)=2*p-3*L.length := by
  have k := congrArg (fun x : Rat => (p:Rat)*x) (h.flux id)
  dsimp only [id] at k
  have v := h.total
  grind

theorem noMissing (l : Large p) (h : Parallel p T B c L) (a : tiny p (B-T)) :
    ∀ z∈L,inside p T z := by
  let w := closeWeight p T
  obtain ⟨k,d,e,u,_⟩ := insideCount l T L h.slabs
  have g : w T-w B=T-B := by
    have b : tiny p (T-T) := (tiny.zero _).change (by grind)
    simp only [w,closeWeight,if_pos a,if_pos b];grind
  have f := h.flux w
  rw [g] at f
  have t := congrArg (fun y : Rat => (p:Rat)*y) f
  dsimp only at t
  have z := tiny.of (((smallWeight p T 1).sub (smallWeight p T (-1))).reg)
  have j := h.distance
  apply u
  by_cases o : k=L.length
  · exact o
  apply False.elim
  apply nonzero l (k:=L.length-k) (by omega) (by have := h.count;omega)
  apply ((e.sub z).add (tiny.of (twoO p))).change
  have v := congrArg (fun j : Nat => (j:Rat)) (Nat.sub_add_cancel d)
  dsimp only at v;rw [Rat.natCast_add] at v
  unfold w at t;grind

theorem reaches (l : Large p) (h : Parallel p T B c L) (a : tiny p (B-T))
    (v : r=1 ∨ r= -1) : tiny p (r-T) := by
  by_cases b : tiny p (r-T)
  · exact b
  let w := fun x : Rat => if x=r then (1:Rat) else 0
  have z (x) (u : tiny p (x-T)) : w x=0 := by
    have : x≠r := fun f => b (f ▸ u)
    exact if_neg this
  have t (R : List Row) (m : ∀ x∈R,inside p T x) : total R (score w)=0 := by
    induction R with
    | nil => exact nil _
    | cons x R ih =>
      rw [List.forall_mem_cons] at m
      rw [cons,ih m.2];unfold score;rw [z _ m.1.1,z _ m.1.2];grind
  have e := h.flux w
  rw [t L (noMissing l h a),z _ a,z T ((tiny.zero _).change (by grind))] at e
  have j : w 1-w (-1)≠0 := by rcases v with rfl|rfl <;> unfold w <;> grind
  exact False.elim (j (by grind))

theorem exactOrder (l : Large p) (h : Parallel p T B c L) : O p (p*c) := by
  by_cases v : O p (p*c)
  · exact v
  have m : O p ((p*c)*(T-B)) := by
    rw [h.distance];exact ((twoO p).mul (integer p p)).sub ((threeO p).mul (integer p L.length))
  have a : tiny p (B-T) := by
    apply ((l.smallInv v).mul m).neg.change
    rw [←Rat.mul_assoc,Rat.inv_mul_cancel _ (Fork.nz v)];grind
  exact False.elim (l.two (((reaches l h a (r:=1) (.inl rfl)).sub
    (reaches l h a (r:= -1) (.inr rfl))).change (by grind)))
end Two20
