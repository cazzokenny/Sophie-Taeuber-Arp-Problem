import Subsystem
open Sparse97
namespace Pack104
attribute [local simp] Rat.zero_add Rat.add_zero
set_option maxHeartbeats 2000000

/- Complete selected equations to an ordered list. If a required row
was the omitted equation, move it to the front, exchange it with the
negative sum, and put all rows in the original order. -/
def arrange : Equations → Nat → Equations
 | [],_ => []
 | h::t,w =>
   let l := arrange t (w/8)
   l.insertIdx (min (w%8) l.length) h

theorem arrangePerm (A : Equations) (w : Nat) : (arrange A w).Perm A := by
  induction A generalizing w with
  | nil => exact .nil
  | cons a A ih =>
    rw [arrange]
    exact (List.perm_insertIdx a _ (Nat.min_le_right _ _)).trans (.cons a (ih _))

def opposite : Equations → List Int
 | [] => []
 | h::t => Prime98.combine (-1) h (opposite t)

def exchange : Equations → Equations
 | [] => []
 | a::l => opposite (a::l)::l

def rowZero (v : List Rat) (A : Equations) := ∀a∈A,scalar a v=0

variable {v : List Rat} {L M : Equations} {n : Nat}

theorem scalarCombine (c : Int) (a b : List Int) (v : List Rat) :
    scalar (Prime98.combine c a b) v=(c:Rat)*scalar a v+scalar b v := by
  unfold scalar
  induction a generalizing b v with
  | nil => simp [Prime98.combine]
  | cons x a ih =>
    cases v with
    | nil => simp
    | cons y v =>
      cases b with
      | nil =>
        have r := ih [] v
        simp only [Prime98.combine,List.zipWith_cons_cons,List.sum_cons,
          List.zipWith_nil_left,List.sum_nil,Rat.intCast_mul] at r ⊢
        clear ih
        grind
      | cons z b =>
        have r := ih b v
        simp only [Prime98.combine,List.zipWith_cons_cons,List.sum_cons,
          Rat.intCast_mul,Rat.intCast_add] at r ⊢
        clear ih
        grind

theorem oppositeZero (h : rowZero v L) : scalar (opposite L) v=0 := by
  induction L with
  | nil => simp [opposite,scalar]
  | cons a l ih =>
    obtain ⟨f,g⟩ := List.forall_mem_cons.mp h
    rw [opposite,scalarCombine,f,ih g]
    simp

theorem exchangeOk (h : rowZero v (exchange L)) : rowZero v L := by
  cases L with
  | nil => exact h
  | cons a l =>
    obtain ⟨u,r⟩ := List.forall_mem_cons.mp h
    refine List.forall_mem_cons.mpr ⟨?_,r⟩
    rw [opposite,scalarCombine,oppositeZero r] at u
    simp at u
    grind

theorem permute (h : rowZero v (arrange L n)) : rowZero v L :=
  fun a m => h a ((arrangePerm L n).mem_iff.mpr m)

/-- The fields store the variable order, an optional pre-permutation,
the final permutation and all unselected coefficients. -/
structure Frame where
  names : Nat
  preparation : Nat
  order : Nat
  remaining : List Nat

def names : Nat → Nat → List Nat
 | 0,_ => []
 | n+1,z => z%8 :: names n (z/8)

def coefficients : Nat → Nat → List Int
 | 0,_ => []
 | n+1,z => (((z%512:Nat):Int)-256) :: coefficients n (z/512)

def prepare (L : Equations) (p : Nat) :=
 if p=0 then L else exchange (arrange L (p-1))

def complete (t : Target) (a : Frame) : Equations :=
 let n := t.dimension
 let rest := a.remaining.map (coefficients ((n+1)*(n+2)/2))
 arrange (prepare (t.selected ++ rest) a.preparation) a.order

def matrix (t : Target) (a : Frame) : Entry :=
 ⟨names t.dimension a.names,complete t a,[],t.dimension-1,[],[]⟩

theorem named (n z : Nat) : (names n z).length=n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp [names,ih]

theorem prepareOk {p : Nat} (h : rowZero v (prepare L p)) : rowZero v L := by
  unfold prepare at h
  split at h
  · exact h
  exact permute (exchangeOk h)

theorem recover {t : Target} {a : Frame} (h : rowZero v (complete t a)) :
    rowZero v t.selected := by
  have u := prepareOk (permute h)
  exact (List.forall_mem_append.mp u).1

theorem transfer {e : Entry} (g : bans e.ids.length e.equations) : Excludes e := by
  intro x _ h
  exact g (coordinates e.ids x) (indexedZero h)

theorem completeBan {t : Target} (h : bans t.dimension t.selected) (a : Frame) :
    bans t.dimension (complete t a) := by
  intro x u
  apply h x
  simp only [zeroAt,indexed,rows,List.forall_mem_map,quadVal] at u ⊢
  exact recover (t:=t) (a:=a) u

theorem matrixOk {t : Target} (h : bans t.dimension t.selected) (a : Frame) :
    Excludes (matrix t a) := by
  apply transfer
  simp only [matrix,named]
  exact completeBan h a

#print axioms matrixOk
end Pack104
