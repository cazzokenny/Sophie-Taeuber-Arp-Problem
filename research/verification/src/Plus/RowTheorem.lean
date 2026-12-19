import Plus.RowGrid
import Plus.RowBranches
open Poly Poly.Edge Shapes10
namespace Rows35
set_option maxHeartbeats 1600000

def Shallow (p e D : Nat) (u : Box) :=
  ∃ j, AtPower p (lengthDiff u).natAbs j ∧ e-j≤D
def Different (cs : List Box) := cs.Pairwise (fun a b => ¬Cong a b)
def Represents (set : List Piece) (u : Box) := ∃ t∈set, Cong u (shape t)
def quadrilateralCount (ps : List Box) := (ps.filter fun b => decide (sides b=4)).length
def OnGrid (ps : List Box) (z : Drawing) :=
  z.quads.length=quadrilateralCount ps ∧
  ∀ t∈z.five, ∃ u∈ps, sides u=5 ∧ Cong u (shape t)
def budget (ps : List Box) (z : Drawing) := 12+6*z.runs.length+2*quadrilateralCount ps

variable {p S M e D : Nat} {ps cs : List Box} {z : Drawing} {ts : List Piece}

theorem readDepth {u : Box} {t : Piece} (c : Cong u (shape t)) :
    Shallow p e D u ↔ Depth p e D t := by
  unfold Shallow Depth
  rw [reading c]
  exact ⟨fun ⟨j,a,b⟩ => ⟨j,a,by omega⟩,fun ⟨j,a,b⟩ => ⟨j,a,by omega⟩⟩

theorem representatives (d : Different cs)
    (a : ∀ u∈cs, Represents ts u ∧ Shallow p e D u) :
    ∃ xs : List Piece, xs.length=cs.length ∧ Distinct xs ∧
      (∀ t∈xs,t∈ts ∧ Depth p e D t ∧ ∃ u∈cs,Cong u (shape t)) := by
  induction cs with
  | nil => exact ⟨[],rfl,by simp [Distinct],by simp⟩
  | cons q cs ih =>
    rw [Different,List.pairwise_cons] at d
    rw [List.forall_mem_cons] at a
    obtain ⟨⟨t,n,h⟩,low⟩ := a.1
    obtain ⟨xs,l,v,w⟩ := ih d.2 a.2
    refine ⟨t::xs,by rw [List.length_cons,List.length_cons,l],?_,?_⟩
    · rw [Distinct,List.pairwise_cons]
      refine ⟨?_,v⟩
      intro y m c
      obtain ⟨u,i,f⟩ := (w _ m).2.2
      exact d.1 u i (h.trans (c.trans f.symm))
    rw [List.forall_mem_cons]
    refine ⟨⟨n,(readDepth h).mp low,q,List.mem_cons_self,h⟩,?_⟩
    intro y n
    obtain ⟨r,b,u,i,f⟩ := w _ n
    exact ⟨r,b,u,List.mem_cons_of_mem _ i,f⟩

/-- The first bound is valid even with all pentagons, before any resolution. -/
theorem allPentagons (hp : IsPrime p) (big : 11≤p)
    (g : EqualGrid (p^e*M : Nat) p ps) (d : Different cs)
    (a : ∀ u∈cs, u∈ps ∧ sides u=5 ∧ Shallow p e D u) :
    ∃ n, 2*p*n^2≤Q p M D ∧ Q p M D<2*p*(n+1)^2 ∧ cs.length≤n*V (H p M D) := by
  have lifted : ∃ ts : List Piece, ∀ u∈cs, Represents ts u ∧ Shallow p e D u := by
    clear d
    induction cs with
    | nil => exact ⟨[],by simp⟩
    | cons u cs ih =>
      rw [List.forall_mem_cons] at a
      obtain ⟨t,c,_⟩ := canonical (g.ok _ a.1.1) a.1.2.1
      obtain ⟨ts,w⟩ := ih a.2
      refine ⟨t::ts,?_⟩
      rw [List.forall_mem_cons]
      refine ⟨⟨⟨t,List.mem_cons_self,c⟩,a.1.2.2⟩,?_⟩
      intro v m
      obtain ⟨⟨s,n,j⟩,b⟩ := w v m
      exact ⟨⟨s,List.mem_cons_of_mem _ n,j⟩,b⟩
  obtain ⟨ts,b⟩ := lifted
  obtain ⟨xs,w,v,k⟩ := representatives d b
  obtain ⟨n,l,h⟩ := floorExists (by omega : 0<p) (Q p M D)
  refine ⟨n,l,h,?_⟩
  rw [←w]
  refine squareCount (e:=e) hp big ?_ v h
  intro t m
  obtain ⟨_,b,u,i,c⟩ := k t m
  exact ⟨fromGrid g (a u i).1 (a u i).2.1 c,b⟩

theorem fromResolution (g : EqualGrid S p ps) (f : OnGrid ps z) (r : Resolved z) :
    ∃ rows : List (List Piece), Live rows ∧ rows.length≤budget ps z ∧
      (∀ t,t∈rows.flatten ↔ t∈z.five) ∧ (∀ t∈rows.flatten,Fits p S t) := by
  have k : ∀ t∈z.five,Fits p S t := by
    intro t m
    obtain ⟨u,n,v,c⟩ := f.2 _ m
    exact fromGrid g n v c
  obtain ⟨rows,l,a,b⟩ := splitRows (resolution r) (fun t m => (k t m).height)
  rw [f.1] at b
  exact ⟨rows,l,b,a,fun t w => k t ((a t).mp w)⟩

/-- Study 35, Section 1, at every depth including zero. The list cs may
    contain any one representative of each retained shape at that depth.
    Q equals p times the determinant area in the new scale. -/
theorem pentagonRows (hp : IsPrime p) (big : 11≤p) (g : EqualGrid (p^e*M : Nat) p ps)
    (r : Resolved z) (f : OnGrid ps z) (d : Different cs)
    (a : ∀ u∈cs, Represents z.five u ∧ Shallow p e D u) :
    (∃ n J, 2*p*n^2≤Q p M D ∧ Q p M D<2*p*(n+1)^2 ∧
      Optimal p M D (budget ps z) n J ∧ cs.length≤J) ∧
    p*cs.length^3≤4*(V (H p M D))^2*budget ps z*Q p M D := by
  obtain ⟨xs,w,v,k⟩ := representatives d a
  obtain ⟨rows,l,b,c,t⟩ := fromResolution g f r
  have sub := fun y (m : y∈xs) => (c y).mpr (k y m).1
  have fit : Ready p e D M xs := fun y m => ⟨t _ (sub y m),(k y m).2.1⟩
  rw [←w]
  exact estimate hp big fit v sub t l b
end Rows35
