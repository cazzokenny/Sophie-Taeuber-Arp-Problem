import Plus.RowCube
namespace Rows35
set_option maxHeartbeats 1500000

/-- A slot on one bank of a straight run in the resolved dissection.
    Only retained pentagon corners are marked. The other slots include zeros. -/
inductive Slot where
 | blank
 | left (t : Piece)
 | right (t : Piece)

def Slot.l : Slot → Nat | .left _ => 1 | _ => 0
def Slot.r : Slot → Nat | .right _ => 1 | _ => 0
def Slot.list : Slot → List Piece | .blank => [] | .left t | .right t => [t]
def Slot.start : Slot → Nat | .blank => 0 | .left t => t.h | .right t => t.h-t.c
def Slot.finish : Slot → Nat | .blank => 0 | .left t => t.h-t.c | .right t => t.h

/-- A discarded mark is labelled by a quadrilateral corner. A branch
    continuing through a further junction uses the endpoint of its run. -/
structure Joint where
  discarded : Option Nat
  endpoint : Option Nat
def Joint.fee (j : Joint) := j.discarded.toList.length+j.endpoint.toList.length

structure Legal (x : Slot) (j : Joint) (y : Slot) : Prop where
  angle : x.r+y.l+j.discarded.toList.length=1
  between : x≠.blank → y≠.blank → j.discarded=none
  whole : x≠.blank → y≠.blank → j.endpoint=none → x.finish=y.start

def Starts : Slot → List (List Piece) → Prop
 | .blank,_ => True
 | .left t,rs => ∃ a b,rs=(t::a)::b
 | .right t,rs => ∃ a b,rs=(a++[t])::b

def Live (rs : List (List Piece)) := ∀ l∈rs, Run l

variable {x y : Slot} {j : Joint} {rs : List (List Piece)} {t u : Piece}
theorem runEnd {a : List Piece} (s : Run (a++[u])) (k : t.h+u.c=u.h) :
    Run ((a++[u])++[t]) := by
  induction a with
  | nil => exact ⟨k,by trivial⟩
  | cons z a ih =>
    cases a with
    | nil => exact ⟨s.1,ih (tailRun s)⟩
    | cons b a => exact ⟨s.1,ih (tailRun s)⟩

/-- A local extension pays at most one new row and gives a one-bit credit
    to the next slot if the mark points right. -/
def Extend (x y : Slot) (j : Joint) (rs : List (List Piece)) :=
  ∃ out : List (List Piece), Starts x out ∧ Live out ∧
    (∀ t, t∈out.flatten ↔ t∈x.list ∨ t∈rs.flatten) ∧
    out.length+y.r≤rs.length+x.r+j.fee

theorem fresh (g : Live rs) (a : x≠.blank) (l : 1+y.r≤x.r+j.fee) : Extend x y j rs := by
  refine ⟨x.list::rs,?_,?_,?_,?_⟩
  · cases x with
    | blank => exact False.elim (a rfl)
    | left t => exact ⟨[],rs,rfl⟩
    | right t => exact ⟨[],rs,rfl⟩
  · unfold Live;rw [List.forall_mem_cons]
    exact ⟨by cases x <;> trivial,g⟩
  · simp
  rw [List.length_cons];omega

theorem grow (g : Live rs) (a : Starts y rs) (v : Legal x j y)
    (fit : ∀ t∈x.list++y.list,t.c<t.h) : Extend x y j rs := by
  have angle := v.angle
  by_cases f : x=.blank
  · subst x
    refine ⟨rs,trivial,g,by simp [Slot.list],?_⟩
    unfold Joint.fee;cases y <;> simp only [Slot.l,Slot.r] at * <;> omega
  by_cases h : y=.blank
  · subst y
    apply fresh g f
    unfold Joint.fee;simp only [Slot.r,Slot.l] at *;omega
  have b := v.between f h
  have bits : x.r=y.r := by
    rw [b] at angle
    cases y <;> simp [Slot.l,Slot.r] at * <;> omega
  by_cases e : j.endpoint=none
  · have eq := v.whole f h e
    cases x with
    | blank => contradiction
    | left t =>
      cases y with
      | blank => contradiction
      | right u => simp [Slot.r] at bits
      | left u =>
        obtain ⟨l,r,rfl⟩ := a
        have k := fit t (by simp [Slot.list])
        have w : u.h+t.c=t.h := by simp only [Slot.finish,Slot.start] at eq;omega
        rw [Live,List.forall_mem_cons] at g
        refine ⟨(t::u::l)::r,⟨u::l,r,rfl⟩,?_,?_,?_⟩
        · rw [Live,List.forall_mem_cons];exact ⟨⟨w,g.1⟩,g.2⟩
        · simp [Slot.list]
        simp [Slot.r]
    | right t =>
      cases y with
      | blank => contradiction
      | left u => simp [Slot.r] at bits
      | right u =>
        obtain ⟨l,r,rfl⟩ := a
        have k := fit u (by simp [Slot.list])
        have w : t.h+u.c=u.h := by simp only [Slot.finish,Slot.start] at eq;omega
        rw [Live,List.forall_mem_cons] at g
        refine ⟨((l++[u])++[t])::r,⟨l++[u],r,rfl⟩,?_,?_,?_⟩
        · rw [Live,List.forall_mem_cons];exact ⟨runEnd g.1 w,g.2⟩
        · intro z;simp [Slot.list];grind
        simp [Slot.r]
  apply fresh g f
  unfold Joint.fee
  cases q : j.endpoint with
  | none => contradiction
  | some i => simp;omega
end Rows35
