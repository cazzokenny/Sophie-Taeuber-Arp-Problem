import Plus.TwinUnit
open Poly Poly.Edge Contact Fork
namespace Two20
set_option maxHeartbeats 3400000
set_option linter.unusedSectionVars false
variable {p : Nat} {x y z a b c d : Rat}

variable {F H : Figure} {s t : Row} {i : Axis}

variable {T B r : Rat} {L : List Row}

theorem noShort (l : Large p) (h : Parallel p T B c L) (z : s∈L) : ¬tiny p s.h := by
  let w := closeWeight p s.lo
  obtain ⟨k,e,t,_,f⟩ := insideCount l s.lo L h.slabs
  have a := ((smallWeight p s.lo T).sub (smallWeight p s.lo B)).mul (exactOrder l h)
  have b := tiny.of ((smallWeight p s.lo 1).sub (smallWeight p s.lo (-1))).reg
  have v := congrArg (fun x : Rat => (p:Rat)*x) (h.flux w)
  dsimp only at v;unfold w at v
  intro u
  have q : k≠0 := fun g => f g _ z ⟨u,(tiny.zero _).change (by grind)⟩
  exact nonzero l (k:=k) (by omega) (by have := h.count;omega)
    (((b.sub a).sub t).change (by grind))

theorem parallelUnit (l : Large p) (h : Parallel p T B c L) (d : ¬O p c) :
    O p (p*c) ∧ ¬tiny p (p*c) := by
  refine ⟨exactOrder l h,?_⟩
  rintro ⟨v,k,e⟩
  exact d (k.change (mulCancel l.ne (by grind)))

theorem distanceO (l : Large p) (h : Parallel p T B c L) (d : ¬O p c) : O p (T-B) := by
  have z := (parallelUnit l h d).2
  have b : p*c≠0 := by intro e;apply z;rw [e];exact tiny.zero _
  have v : O p ((p*c)*(T-B)) := by
    rw [h.distance];exact ((twoO p).mul (integer p p)).sub ((threeO p).mul (integer p L.length))
  apply ((l.integralInv z).mul v).change
  rw [←Rat.mul_assoc,Rat.inv_mul_cancel _ b];grind

theorem regularCount (l : Large p) (r : Rat) (L : List Row) (a : ∀ z∈L,slab p z) :
    ∃ k : Nat, k≤L.length ∧ tiny p (p*total L (score (moment p r))-3*k) ∧
      (k=L.length → ∀ z∈L,O p z.h) := by
  induction L with
  | nil => exact ⟨0,by decide,(tiny.zero _).change (by simp [nil];grind),by simp⟩
  | cons z L ih =>
    rw [List.forall_mem_cons] at a
    obtain ⟨k,e,t,b⟩ := ih a.2
    by_cases u : O p z.h
    · obtain ⟨j,m,d⟩ := slabBit l r a.1
      refine ⟨k+j,by rw [List.length_cons];omega,(t.add d).change ?_,?_⟩
      · rw [cons,Rat.natCast_add];grind
      intro n;rw [List.length_cons] at n
      exact List.forall_mem_cons.mpr ⟨u,b (by omega)⟩
    have d : tiny p (p*score (moment p r) z) := by
      apply (((l.smallInv u).scale (threeO _)).mul ((momentO p r z.hi).sub (momentO p r z.lo))).change
      rw [←a.1.ident];unfold score;rw [a.1.1];grind
    exact ⟨k,by rw [List.length_cons];omega,(t.add d).change (by rw [cons];grind),
      by rw [List.length_cons];omega⟩

theorem heights (l : Large p) (h : Parallel p T B c L) (d : ¬O p c) :
    ∀ z∈L,O p z.h ∧ O p z.h⁻¹ ∧ ¬O p z.u := by
  let w := moment p T
  obtain ⟨k,e,t,f⟩ := regularCount l T L h.slabs
  have g : w T-w B=T-B := by
    have b : O p (T-T) := (O.zero _).change (by grind)
    have a : O p (B-T) := (distanceO l h d).neg.change (by grind)
    simp only [w,moment,if_pos a,if_pos b];grind
  have y := h.flux w
  rw [g] at y
  have v := congrArg (fun x : Rat => (p:Rat)*x) y
  dsimp only at v;unfold w at v
  have m := tiny.of ((momentO p T 1).sub (momentO p T (-1)))
  have j := h.distance
  have n : k=L.length := by
    by_cases o : k=L.length
    · exact o
    apply False.elim
    apply nonzero l (k:=L.length-k) (by omega) (by have := h.count;omega)
    apply ((t.sub m).add (tiny.of (twoO p))).change
    have b := congrArg (fun j : Nat => (j:Rat)) (Nat.sub_add_cancel e)
    dsimp only at b;rw [Rat.natCast_add] at b;grind
  intro z a
  have b := f n z a
  exact ⟨b,l.integralInv (noShort l h a),
    fun q => l.three ((tiny.of (q.mul b)).change (h.slabs z a).2)⟩

variable {s0 : Int} {ps : List Box} {C D : Box}

/-- The unpaired side of C lies on the upper support and that of D
on the lower support. No assumptions about other slots or positions. -/
def unpaired (s : Int) (C D : Box) (i : Axis) :=
  (tile s C i).u-(tile s C i).v=0 ∧ (tile s D i).u+(tile s D i).v=0

theorem parallelGrid (l : Large p) (g : EqualGrid s0 p ps) (e : exceptions ps=[C,D])
    (f : unpaired s0 C D i) :
    ∃ L, Parallel p (tile s0 C i).hi (tile s0 D i).lo (imbalance s0 C) L ∧
      ∀ z∈ps,para z → score id (tile s0 z i)≠0 → tile s0 z i∈L := by
  have x : C∈ps := (List.mem_filter.mp (show C∈exceptions ps by rw [e];simp)).1
  have y : D∈ps := (List.mem_filter.mp (show D∈exceptions ps by rw [e];simp)).1
  have a := goodTile g x
  have b := goodTile g y
  obtain ⟨L,k,track,all⟩ := trackSlabs g i ps (fun _ m => m)
  have h (w) : score w (tile s0 C i)+score w (tile s0 D i)+total L (score w)=w 1-w (-1) := by
    have b0 := all w
    rw [allWeights g,e,cons,cons,nil] at b0;grind
  have u := countBound l a b i L k (by rw [h];simp only [id];grind)
  obtain ⟨v,w⟩ := f
  have o := difference s0 C i
  have q := difference s0 D i
  rw [opposite g e] at q
  have r := a.lengths i
  have m : (tile s0 C i).u+(tile s0 C i).v=imbalance s0 C ∧
      (tile s0 D i).u-(tile s0 D i).v=imbalance s0 C := by
    unfold imbalance;split at o <;> split at q <;> split <;> grind
  refine ⟨L,⟨k,by omega,?_⟩,track⟩
  intro w'
  have t := h w'
  unfold score at t
  rw [v,w,m.1,m.2] at t
  unfold score;grind

/-- The valuation in Study 20, Theorem B. The real lower bound
and the equality geometry are separate questions. -/
theorem orderOne (hp : IsPrime p) (lp : 7≤p) (g : EqualGrid s0 p ps)
    (e : exceptions ps=[C,D]) (f : unpaired s0 C D i) :
    ¬O p (imbalance s0 C) ∧ O p (p*imbalance s0 C) ∧ ¬tiny p (p*imbalance s0 C) := by
  have l : Large p := ⟨hp,lp⟩
  have d := (denominator hp lp g e).2.2.1
  obtain ⟨_,h,_⟩ := parallelGrid l g e f
  exact ⟨d,parallelUnit l h d⟩

/-- The direction is allowed to be any of the three axes. Every
parallelogram with an edge in that direction has unit transverse
height at p and edge length of order −1 in side-one coordinates. -/
theorem gridSteps (hp : IsPrime p) (lp : 7≤p) (g : EqualGrid s0 p ps)
    (e : exceptions ps=[C,D]) (f : unpaired s0 C D i) {z : Box} (m : z∈ps)
    (a : para z) (v : (tile s0 z i).u≠0) :
    O p (tile s0 z i).h ∧ O p (tile s0 z i).h⁻¹ ∧
      ¬O p (tile s0 z i).u ∧ O p (p*(tile s0 z i).u) := by
  have l : Large p := ⟨hp,lp⟩
  have d := (denominator hp lp g e).2.2.1
  obtain ⟨L,h,t⟩ := parallelGrid l g e f
  have q : (tile s0 z i).v=0 := by
    have b := difference s0 z i
    have k : delta s0 z=0 := by simp [delta,(parValues 0 z (g.ok _ m) a).1]
    rw [k] at b;split at b <;> grind
  have non : score id (tile s0 z i)≠0 := by
    have k : score id (tile s0 z i)=(tile s0 z i).u*(tile s0 z i).h := by
      simp only [score,Row.h,q,id];grind
    rw [k];intro r
    have := (goodTile g m).pos i
    have := Rat.mul_eq_zero.mp r;grind
  have b := t z m a non
  obtain ⟨w,j,k⟩ := heights l h d _ b
  exact ⟨w,j,k,((threeO p).mul j).change (h.slabs _ b).ident.symm⟩
end Two20
