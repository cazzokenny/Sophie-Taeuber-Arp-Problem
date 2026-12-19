import Plus.WidthCharges
open Mixed
namespace Drift
set_option maxHeartbeats 1400000
/-- A nonhexagon is read from an acute vertex. Each entry gives the
angle type at the *next* vertex and the incidence of this edge with
a complete centre. The last entry must return to an acute vertex. -/
structure Rim where
  tile : Six Rat
  cycle : List (Bool × Bool)
def allowed (a : Bool) : List (Bool × Bool) → Prop
 | [] => a=false
 | (b,z)::xs => (z=true → a=true ∧ b=true) ∧ allowed b xs
def turns (l : List (Bool × Bool)) := (l.map Prod.fst).count true
def whole (l : List (Bool × Bool)) := (l.map Prod.snd).count true
def Rim.ok (n : Nat) (r : Rim) :=
  r.cycle.length=n ∧ n+turns r.cycle=3*(n-2) ∧ allowed false r.cycle
def edges (l : List Rim) := (l.map (fun r => whole r.cycle)).sum

theorem endPairs {l : List (Bool × Bool)} (k : Bool) (h : allowed k l) :
    whole l≤turns l ∧ (k=false → whole l≤turns l-1) := by
  induction l generalizing k with
  | nil => simp [whole,turns]
  | cons x l ih =>
    obtain ⟨b,z⟩ := x
    obtain ⟨p,q⟩ := h
    have u := ih b q
    cases b <;> cases z <;> cases k <;>
      simp [whole,turns] at p u ⊢ <;> omega

theorem rimCount {l : List Rim} {n : Nat} (h : ∀ r∈l, Rim.ok n r) :
    edges l≤(3*(n-2)-n-1)*l.length := by
  induction l with
  | nil => simp [edges]
  | cons r l ih =>
    simp only [List.forall_mem_cons] at h
    obtain ⟨_,w,q⟩ := h.1
    have g := (endPairs false q).2 rfl
    have p := ih h.2
    change whole r.cycle+edges l≤_
    rw [List.length_cons,Nat.mul_add,Nat.mul_one];omega

/-- Incidences of incomplete tiles. Events record nonregular points
and all six corners. A tile of a given kind occurs in just one list.
Outside contacts are counted on the incomplete side of every exit. -/
structure Census where
  ev : List Event
  tri : List Rim
  quad : List Rim
  pent : List Rim

def Census.ts (z : Census) := (z.ev.flatMap Event.group).map Miss.tile ++
     (z.tri++z.quad++z.pent).map Rim.tile
def Census.count (z : Census) := exits (z.ev.flatMap Event.group) +
    edges z.tri+edges z.quad+edges z.pent
structure Census.Ok (z : Census) : Prop where
  tri : ∀ r∈z.tri, Rim.ok 3 r
  quad : ∀ r∈z.quad, Rim.ok 4 r
  pent : ∀ r∈z.pent, Rim.ok 5 r
  events : ∀ e∈z.ev, e.ok
  allAcute : acute z.ev=3*z.tri.length+2*z.quad.length+z.pent.length
  outer : corners z.ev=6

theorem census {z : Census} (h : z.Ok) :
    z.ts.length≤6+13*z.tri.length+9*z.quad.length+5*z.pent.length ∧
    4*z.ts.length+3*z.count≤96+205*z.tri.length+141*z.quad.length+80*z.pent.length := by
  have a := rimCount h.tri
  have b := rimCount h.quad
  have c := rimCount h.pent
  have q := charges h.events
  rw [h.allAcute,h.outer] at q
  simp only [Census.ts,Census.count,List.length_append,List.length_map]
  omega
#print axioms census
end Drift
