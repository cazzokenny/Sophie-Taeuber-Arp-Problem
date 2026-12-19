import Branches
open Search74 Polygon72 Linear78
namespace Batch79
set_option maxHeartbeats 1000000

/-- States reached after the first few visits. These states partition
the enumeration by its own branching rule. -/
def prefixStates (z : Disk) : Nat → MapWords → Table → List Table
  | 0,_,T => [T]
  | _+1,[],T => [T]
  | n+1,w::ws,T => (prepare z.r z.pin w).flatMap fun u =>
    if consistent T u && viable z.r z.k ws (u::T) then prefixStates z n ws (u::T)
    else []

theorem prefixCover (z : Disk) {T X : Table} {W : MapWords}
    (m : X∈sweep z.r z.k z.pin W T) (d : Nat) :
    ∃q∈prefixStates z d W T,X∈sweep z.r z.k z.pin (W.drop d) q := by
  induction d generalizing T W with
  | zero => exact ⟨_,List.mem_cons_self,m⟩
  | succ d ih =>
    cases W with
    | nil => exact ⟨_,List.mem_cons_self,m⟩
    | cons w ws =>
      rw [sweep,List.mem_flatMap] at m
      obtain ⟨u,a,b⟩ := m
      split at b
      · rename_i e
        obtain ⟨q,m,x⟩ := ih b
        refine ⟨_,?_,x⟩
        rw [prefixStates,List.mem_flatMap]
        exact ⟨_,a,by rw [if_pos e];exact m⟩
      contradiction

def casesAt (z : Disk) (j d : Nat) : List Table :=
  match (roots z)[j]? with
  | none => []
  | some v =>
    if consistent [] v && viable z.r z.k z.rest [v] then prefixStates z d z.rest [v] else []

def portion (z : Disk) (d : Nat) (T : Table) : List Table :=
  let W := z.rest.drop d
  cached z.r z.k W (W.map (prepare z.r z.pin)) T

theorem sections (z : Disk) {j : Nat} {X : Table} (m : X∈part z j) (d : Nat) :
    ∃q∈casesAt z j d,X∈portion z d q := by
  unfold part at m
  unfold casesAt
  cases e : (roots z)[j]? with
  | none => simp [e] at m
  | some v =>
    simp only [e,below] at m
    split at m
    · rename_i g
      rw [cacheEq] at m
      obtain ⟨q,a,b⟩ := prefixCover z m d
      refine ⟨q,?_,?_⟩
      · simpa only [if_pos g]
      · simpa only [portion,cacheEq]
    contradiction

def Closed (z : Disk) (j : Nat) :=
  ∀X∈part z j,∃p,verify 0 z.r z.k X p=true

theorem eitherWay (z : Disk) {j n : Nat} {ps : List Proof}
    (h : checked z j n ps=true) : Closed z j :=
  fun _ m => findProof ((Bool.and_eq_true _ _).mp h).2 m

def block (z : Disk) (j d lo len : Nat) :=
  (((casesAt z j d).drop lo).take len).flatMap (portion z d)

def chunk (z : Disk) (j d lo len count : Nat) (ps : List Proof) :=
  let t := block z j d lo len
  decide (t.length=count) && accepts 0 z.r z.k t ps

def GoodPart (z : Disk) (j d lo len : Nat) :=
  ∃count ps,chunk z j d lo len count ps=true

theorem usesPart {z : Disk} {j d lo len i : Nat} {X : Table} {q : Table}
    (g : GoodPart z j d lo len) (a : (casesAt z j d)[i]?=some q)
    (b : lo≤i) (e : i<lo+len) (m : X∈portion z d q) : ∃p,verify 0 z.r z.k X p=true := by
  obtain ⟨_,_,h⟩ := g
  apply findProof ((Bool.and_eq_true _ _).mp h).2
  unfold block
  rw [List.mem_flatMap]
  refine ⟨_,List.mem_iff_getElem?.mpr ⟨i-lo,?_⟩,m⟩
  rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop,show lo+(i-lo)=i by omega,a]

theorem pieces {z : Disk} {j d n : Nat} (e : (casesAt z j d).length=n)
    (h : ∀i,i<n → ∃lo len,lo≤i ∧ i<lo+len ∧ GoodPart z j d lo len) : Closed z j := by
  intro X m
  obtain ⟨q,u,v⟩ := sections z m d
  obtain ⟨i,l,a⟩ := List.mem_iff_getElem.mp u
  obtain ⟨_,_,s,t,g⟩ := h i (by omega)
  exact usesPart g (by rw [List.getElem?_eq_getElem l,a]) s t v

theorem collect {z : Disk} {n : Nat} (e : (roots z).length=n)
    (h : ∀j,j<n → Closed z j) : Direct z := by
  intro X m
  obtain ⟨j,u,v⟩ := locate m
  exact h j (by omega) X v

#print axioms collect
#print axioms pieces
end Batch79
