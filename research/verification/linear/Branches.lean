import TableBounds
open Search74 Polygon72
namespace Batch79
set_option maxHeartbeats 1800000

structure Disk where
  r : Nat
  k : Nat
  pin : Arc
  first : Word
  rest : MapWords
  deriving Repr, DecidableEq

def words (z : Disk) : MapWords := z.first::z.rest
def roots (z : Disk) := prepare z.r z.pin z.first
def below (z : Disk) (v : Row) : List Table :=
  if consistent [] v && viable z.r z.k z.rest [v] then
    cached z.r z.k z.rest (z.rest.map (prepare z.r z.pin)) [v]
  else []

def entire (z : Disk) := fast z.r z.k z.pin (words z)
theorem branches (z : Disk) : entire z=(roots z).flatMap (below z) := by
  simp only [entire,fast,words,List.map_cons,cached,roots];rfl

def part (z : Disk) (j : Nat) : List Table :=
  match (roots z)[j]? with
  | some u => below z u
  | none => []

theorem locate {z : Disk} {X : Table} (h : X∈entire z) :
    ∃i,i<(roots z).length ∧ X∈part z i := by
  rw [branches,List.mem_flatMap] at h
  obtain ⟨u,a,b⟩ := h
  obtain ⟨j,l,e⟩ := List.mem_iff_getElem.mp a
  exact ⟨j,l,by simpa only [part,List.getElem?_eq_getElem l,e]⟩

open Linear78
def accepts (n r k : Nat) : List Table → List Proof → Bool
  | [],[] => true
  | t::ts,p::ps => verify n r k t p && accepts n r k ts ps
  | _,_ => false

theorem findProof {n r k : Nat} {ts : List Table} {ps : List Proof} {X : Table}
    (a : accepts n r k ts ps=true) (m : X∈ts) : ∃p,verify n r k X p=true := by
  induction ts generalizing ps with
  | nil => contradiction
  | cons x xs ih =>
    cases ps with
    | nil => contradiction
    | cons y ys =>
      simp only [accepts,Bool.and_eq_true] at a
      rcases List.mem_cons.mp m with rfl|h
      · exact ⟨y,a.1⟩
      exact ih a.2 h

def checked (z : Disk) (j count : Nat) (ps : List Proof) :=
  decide ((part z j).length=count) && accepts 0 z.r z.k (part z j) ps

def Direct (z : Disk) := ∀X∈entire z,∃p,verify 0 z.r z.k X p=true

theorem assemble {z : Disk} {n : Nat} (e : (roots z).length=n)
    (h : ∀j,j<n → ∃ct ps,checked z j ct ps=true) : Direct z := by
  intro X m
  obtain ⟨j,l,y⟩ := locate m
  obtain ⟨_,_,t⟩ := h j (by omega)
  exact findProof (Bool.and_eq_true _ _ |>.mp t).2 y

theorem direct {z : Disk} {ct : Nat} {ps : List Proof}
    (t : (decide ((entire z).length=ct) && accepts 0 z.r z.k (entire z) ps)=true) :
    Direct z := fun _ m => findProof ((Bool.and_eq_true _ _).mp t).2 m

#print axioms assemble
end Batch79
