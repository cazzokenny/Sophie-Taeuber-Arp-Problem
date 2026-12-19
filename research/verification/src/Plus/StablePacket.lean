import Plus.StableVariance
open Std Lean.Grind LinearProof Frames39 Frames39.Grouping
open Poly.Spectrum (Triple tadd normD dotD MatrixData posD csD)
namespace Stable25
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {I K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- A choice of orientation, such as i<j on tile indices. -/
structure IndexOrder (O : Rel I) : Prop where
  strict : ∀ i j,O i j → i≠j
  total : ∀ i j,i≠j → O i j ∨ O j i
variable {O : Rel I} {M : MatrixData I K} {G : Moves K} {r : I → I}
    {u : I → Turn K} {T : List I} {q : K} {i j : I}
open Classical

def entry (G : Moves K) (u : I → Turn K) (q : K) (i j : I) : Entry I K :=
  ⟨i,j,G.inv (u i) ∘ u j,q⟩
noncomputable def packet (O : Rel I) (G : Moves K) (u : I → Turn K)
    (q : K) (i j : I) : List (Entry I K) :=
  if O i j then [entry G u q i j] else if i=j then [] else [entry G u q j i]

noncomputable def terms (O : Rel I) (G : Moves K) (u : I → Turn K)
    (q : K) (T : List I) := T.flatMap (fun i => T.flatMap (packet O G u q i))

def tidy (O : Rel I) (G : Moves K) (L : List (Entry I K)) :=
  ∀ e∈L,O e.i e.j ∧ G.ok e.g ∧ 0<e.w

theorem validEntry (h : Gauge M G r u) (z : 0<q) (l : O i j) :
    tidy O G [entry G u q i j] := by
  intro e a;rw [List.mem_singleton] at a;subst e
  exact ⟨l,G.comp (u:=G.inv (u i)) (v:=u j) (G.closed (h.good i)) (h.good j),z⟩

theorem validPacket (h : Gauge M G r u) (o : IndexOrder O) (z : 0<q) (i j : I) :
    tidy O G (packet O G u q i j) := by
  unfold packet
  split
  · rename_i l;exact validEntry h z l
  rename_i n
  split
  · simp [tidy]
  rename_i a;exact validEntry h z ((o.total _ _ a).resolve_left n)

theorem validTerms (h : Gauge M G r u) (o : IndexOrder O) (z : 0<q) (T : List I) :
    tidy O G (terms O G u q T) := by
  intro e m
  obtain ⟨a,_,v⟩ := List.mem_flatMap.mp m
  obtain ⟨b,_,w⟩ := List.mem_flatMap.mp v
  exact validPacket h o z a b e w

theorem hasTerms (G : Moves K) (u : I → Turn K) (z : 0<q) (m : i∈T) (n : j∈T) (l : O i j) :
    occurs (terms O G u q T) i j := by
  refine ⟨entry G u q i j,List.mem_flatMap.mpr ⟨i,m,List.mem_flatMap.mpr ⟨j,n,?_⟩⟩,z,rfl,rfl⟩
  simp [packet,l]

theorem entryValue (h : Gauge M G r u) (x : I → K) (q : K) (i j : I) :
    edges M [entry G u q i j] x = q*dist x (oriented M u x) i j := by
  simp only [entry,edges,value,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Semiring.add_zero,Function.comp_apply,dist,oriented]
  rw [←transform (h.good i) (x i) (x j) (M.A x i),G.right (h.good i)]

theorem packetValue (h : Gauge M G r u) (O : Rel I) (x : I → K) (q : K) (i j : I) :
    edges M (packet O G u q i j) x = q*dist x (oriented M u x) i j := by
  unfold packet;split
  · exact entryValue h _ _ _ _
  split
  · rename_i a;subst j;simp only [edges,total,List.map_nil,List.sum_nil,dist,delta,normD,minus,tadd]
    grind
  rw [entryValue h];unfold dist;rw [deltaSym]

theorem sumJoin {J : Type} (f : J → K) (L H : List J) :
    total (L++H) f=total L f+total H f := by
  induction L with
  | nil => simp [total];grind
  | cons a t ih =>
    simp only [total,List.cons_append,List.map_cons,List.sum_cons] at ih ⊢;rw [ih];grind

theorem sumFlat {J A : Type} (f : J → K) (L : List A) (b : A → List J) :
    total (L.flatMap b) f=total L (fun i => total (b i) f) := by
  induction L with
  | nil => simp [total]
  | cons a t ih =>
    rw [List.flatMap_cons,sumJoin,ih];simp only [total,List.map_cons,List.sum_cons]

theorem termsValue (h : Gauge M G r u) (O : Rel I) (T : List I) (x : I → K) (q : K) :
    edges M (terms O G u q T) x =
      q*total T (fun i => total T (dist x (oriented M u x) i)) := by
  unfold terms edges
  rw [sumFlat,←sumScale];apply sumEq;intro i _
  rw [sumFlat,←sumScale];apply sumEq;intro j _
  exact packetValue h O x q i j

theorem inverseSize (m : i∈T) : 0<(size T : K)⁻¹ := by
  have p := sizePos (K:=K) m
  have a := Field.inv_mul_cancel (show (size T:K)≠0 by grind)
  by_cases u : 0<(size T:K)⁻¹
  · exact u
  have := OrderedRing.mul_le_mul_of_nonneg_right (show (size T:K)⁻¹≤0 by grind)
    (show 0≤(size T:K) by grind)
  grind

theorem blockBound (h : Gauge M G r u) (O : Rel I) (m : i∈T)
    (same : ∀ j∈T,r j=r i) (x y : I → K) (w : flat (final M G) y)
    (b : total T (plus x (-1) y)=0) :
    2*total T (M.area (plus x (-1) y)) ≤ edges M (terms O G u (size T)⁻¹ T) x := by
  let d := plus x (-1) y
  let v := oriented M u d
  have a : total T (fun j => (d j)^2-normD (v j)) = total T (M.area d) := by
    apply sumEq;intro j _;unfold v oriented MatrixData.area;rw [G.iso (h.good j)]
  have e : total T (fun j => total T (dist x (oriented M u x) j)) =
      total T (fun j => total T (dist d v j)) := by
    apply sumEq;intro j l;apply sumEq;intro k t
    exact invariant h _ y w ((same j l).trans (same k t).symm)
  rw [termsValue h,e,pairIdentity T d v b,a]
  have q := inverseSize (K:=K) m
  have p := sizePos (K:=K) m
  have g := Field.inv_mul_cancel (show (size T:K)≠0 by grind)
  have r1 := OrderedRing.mul_le_mul_of_nonneg_left (posD (sums T v)) (show 0≤(size T:K)⁻¹ by grind)
  have r2 := congrArg (fun t : K => t*total T (M.area d)) g
  dsimp only at r2;change 2*total T (M.area d)≤_
  grind
end Stable25
