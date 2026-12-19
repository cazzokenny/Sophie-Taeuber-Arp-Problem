import Plus.RowSeams
namespace Rows35
set_option maxHeartbeats 1600000
abbrev Tail := List (Joint × Slot)

def Check : Slot → Tail → Prop
 | _,[] => True
 | x,(j,y)::zs => Legal x j y ∧ Check y zs

def marks : Slot → Tail → List Piece
 | x,[] => x.list
 | x,(_,y)::zs => x.list++marks y zs

def cost : Tail → Nat
 | [] => 0
 | (j,_)::zs => j.fee+cost zs

variable {x : Slot} {zs : Tail}

theorem bank (l : Check x zs) (f : ∀ t∈marks x zs,t.c<t.h) :
    ∃ rs : List (List Piece), Starts x rs ∧ Live rs ∧
      (∀ t,t∈rs.flatten ↔ t∈marks x zs) ∧ rs.length≤1+x.r+cost zs := by
  induction zs generalizing x with
  | nil =>
    refine ⟨[x.list],?_,?_,?_,?_⟩
    · cases x with
      | blank => trivial
      | left t => exact ⟨[],[],rfl⟩
      | right t => exact ⟨[],[],rfl⟩
    · rw [Live,List.forall_mem_cons];constructor
      · cases x <;> trivial
      simp
    · simp [marks]
    simp [cost]
  | cons z zs ih =>
    obtain ⟨j,y⟩ := z
    rw [Check] at l
    rw [marks,List.forall_mem_append] at f
    obtain ⟨rs,s,a,v,h⟩ := ih l.2 f.2
    have w : ∀ t∈x.list++y.list,t.c<t.h := by
      rw [List.forall_mem_append]
      refine ⟨f.1,fun t ht => f.2 t ?_⟩
      cases zs with
      | nil => exact ht
      | cons b zs => rw [marks];exact List.mem_append_left _ ht
    obtain ⟨out,u,g,m,p⟩ := grow a s l.1 w
    refine ⟨out,u,g,fun t => by rw [m,v,marks,List.mem_append],?_⟩
    rw [cost];omega

structure Bank where
  first : Slot
  tail : Tail

def Bank.pieces (s : Bank) := marks s.first s.tail
def Bank.drop (s : Bank) := s.tail.flatMap fun a => a.1.discarded.toList
def Bank.stop (s : Bank) := s.tail.flatMap fun a => a.1.endpoint.toList
def Bank.ok (s : Bank) := Check s.first s.tail

theorem paid (s : Bank) : cost s.tail=s.drop.length+s.stop.length := by
  obtain ⟨x,z⟩ := s
  simp only [Bank.drop,Bank.stop]
  induction z with
  | nil => simp [cost]
  | cons a z ih =>
    obtain ⟨j,y⟩ := a
    rw [cost,Joint.fee,ih,List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append]
    simp only;omega

theorem rowsOf {ss : List Bank} (g : ∀ s∈ss, s.ok)
    (h : ∀ t∈ss.flatMap Bank.pieces, t.c<t.h) :
    ∃ rs : List (List Piece), Live rs ∧ (∀ t,t∈rs.flatten ↔ t∈ss.flatMap Bank.pieces) ∧
      rs.length≤2*ss.length+(ss.flatMap Bank.drop).length+(ss.flatMap Bank.stop).length := by
  induction ss with
  | nil => exact ⟨[],by simp [Live],by simp,by simp⟩
  | cons s ss ih =>
    rw [List.forall_mem_cons] at g
    rw [List.flatMap_cons,List.forall_mem_append] at h
    obtain ⟨r,_,a,b,c⟩ := bank g.1 h.1
    obtain ⟨v,i,j,k⟩ := ih g.2 h.2
    refine ⟨r++v,?_,?_,?_⟩
    · rw [Live,List.forall_mem_append];exact ⟨a,i⟩
    · intro t
      rw [List.flatten_append,List.mem_append,b,j,List.flatMap_cons,List.mem_append];rfl
    · rw [paid] at c
      have w : s.first.r≤1 := by cases s.first <;> simp [Slot.r]
      simp only [List.length_append,List.length_cons,List.flatMap_cons]
      omega

/-- Labels are integer indices of distinct corners or endpoints in a finite register. -/
def Once (N : Nat) (l : List Nat) := ∃ pool : List Nat, pool.length=N ∧ l.Nodup ∧ ∀ i∈l,i∈pool
theorem onceBound {N : Nat} {l : List Nat} (h : Once N l) : l.length≤N := by
  obtain ⟨pool,rfl,n,d⟩ := h
  exact Band.sublistBound n d

structure Resolution (q R : Nat) (ss : List Bank) : Prop where
  banks : ss.length=6+2*R
  localRule : ∀ s∈ss,s.ok
  discarded : Once (2*q) (ss.flatMap Bank.drop)
  endpoints : Once (2*R) (ss.flatMap Bank.stop)

theorem splitRows {q R : Nat} {ss : List Bank} (g : Resolution q R ss)
    (h : ∀ t∈ss.flatMap Bank.pieces,t.c<t.h) :
    ∃ rs : List (List Piece), Live rs ∧ (∀ t,t∈rs.flatten ↔ t∈ss.flatMap Bank.pieces) ∧
      rs.length≤12+6*R+2*q := by
  obtain ⟨rs,l,b,v⟩ := rowsOf g.localRule h
  have := onceBound g.discarded
  have := onceBound g.endpoints
  rw [g.banks] at v
  exact ⟨rs,l,b,by omega⟩
end Rows35
