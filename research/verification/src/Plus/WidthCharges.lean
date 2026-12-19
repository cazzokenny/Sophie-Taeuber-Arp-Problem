import Plus.WidthGlobal
open Mixed
namespace Drift
set_option maxHeartbeats 1500000

/-- At an incomplete hexagon, rotate so the missing contacts start at
slot zero. A flat passage obstructs one contact. A bad vertex, or the
two sides of an unmatched endpoint, obstructs two successive contacts. -/
structure Miss where
  tile : Six Rat
  good : List Bool

def Miss.ok (k : Nat) (h : Miss) :=
  h.good.length=6 ∧ h.good.take k=List.replicate k false

def exits (l : List Miss) := (l.map (fun h => h.good.count true)).sum

theorem appendExits (l r : List Miss) : exits (l++r)=exits l+exits r := by
  simp [exits]

theorem missing {l : List Miss} {k : Nat}
    (h : ∀ z∈l, Miss.ok k z) : exits l ≤ (6-k)*l.length := by
  induction l with
  | nil => simp [exits]
  | cons z zs ih =>
    simp only [List.forall_mem_cons] at h
    have p := ih h.2
    obtain ⟨v,w⟩ := h.1
    have g : z.good.count true≤6-k := by
      have e := List.count_le_length (a:=true) (l:=z.good.drop k)
      rw [←List.take_append_drop k z.good,List.count_append,w]
      rw [List.count_eq_zero_of_not_mem (by simp : true ∉ List.replicate k false)]
      simp [v] at e ⊢;omega
    change z.good.count true+exits zs≤_
    rw [List.length_cons,Nat.mul_add,Nat.mul_one];omega

inductive Place where | flat | junction | rim | corner
  deriving DecidableEq

/-- Angles in units of pi/3. At a through tile the two continuations
are distinct slots. Each optional approach holds the first affected
hexagon seen looking backwards on that ray. -/
structure Event where
  place : Place
  acute : Nat
  obtuse : Nat
  turns : List Miss
  through : Option Miss
  left : Option Miss
  right : Option Miss

def Event.angles (e : Event) := match e.place with
  | .flat => e.acute+2*e.obtuse=3
  | .junction => e.acute+2*e.obtuse=6 ∧ e.obtuse≠3
  | .rim => e.acute+2*e.obtuse=3
  | .corner => e.acute+2*e.obtuse=2

def Event.lost (e : Event) := e.turns++e.left.toList++e.right.toList
def Event.group (e : Event) := e.lost++e.through.toList
def Event.tip (e : Event) := if e.place=.corner then 1 else 0
def Event.ok (e : Event) := e.angles ∧ e.turns.length≤e.obtuse ∧
  (e.place≠.flat → e.through=none ∧ e.left=none ∧ e.right=none) ∧
  (∀ z∈e.lost, Miss.ok 2 z) ∧ (∀ z∈e.through.toList, Miss.ok 1 z)

theorem one (x : Option Miss) : x.toList.length≤1 := by cases x <;> simp

theorem charge {e : Event} (h : e.ok) :
    e.group.length≤4*e.acute+e.tip ∧
    4*e.group.length+3*exits e.group≤67*e.acute+16*e.tip := by
  obtain ⟨a,b,c,d,f⟩ := h
  have s := missing d
  have t := missing f
  have l := one e.left;have r := one e.right;have w := one e.through
  unfold Event.group
  rw [List.length_append,appendExits]
  have k : e.lost.length=e.turns.length+e.left.toList.length+e.right.toList.length :=
    by simp [Event.lost,Nat.add_assoc]
  cases he : e.place
  · simp [Event.angles,Event.tip,he] at a ⊢;omega
  all_goals
    obtain ⟨g,i,j⟩ := c (by simp [he])
    simp [Event.angles,Event.tip,he,g,i,j] at a t k ⊢
    omega

def acute (ev : List Event) := (ev.map Event.acute).sum
def corners (ev : List Event) := (ev.map Event.tip).sum

theorem charges {ev : List Event} (g : ∀ e∈ev, e.ok) :
    (ev.flatMap Event.group).length≤4*acute ev+corners ev ∧
    4*(ev.flatMap Event.group).length+3*exits (ev.flatMap Event.group)≤
       67*acute ev+16*corners ev := by
  induction ev with
  | nil => simp [acute,corners,exits]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at g
    have h := charge g.1
    have k := ih g.2
    rw [List.flatMap_cons,appendExits,List.length_append]
    have j : acute (x::xs)=x.acute+acute xs := rfl
    have l : corners (x::xs)=x.tip+corners xs := rfl
    rw [j,l];omega
#print axioms charges
end Drift
