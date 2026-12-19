import Plus.HermitianSharp
import Plus.RaySeparator
open Poly
namespace Shape24
set_option maxHeartbeats 3000000
def plus (h k : H Rat) : H Rat := ⟨h.s+k.s,h.t+k.t,h.u+k.u,h.v+k.v⟩
def polar (h k : H Rat) := h.s*k.t+k.s*h.t-2*h.u*k.u-2*h.v*k.v
def matrices : List Box → H Rat
| [] => ⟨0,0,0,0⟩
| p::ps => plus (grid p) (matrices ps)
def areas : List Box → Rat
| [] => 0
| p::ps => (grid p).det+areas ps
def row (h : H Rat) : List Box → Rat
| [] => 0
| p::ps => gap h (grid p)+row h ps
def energy : List Box → Rat
| [] => 0
| p::ps => row (grid p) ps+energy ps

theorem sumRow (h : H Rat) (ps : List Box) :
    row h ps=polar h (matrices ps)-ps.length*h.det-areas ps := by
  induction ps with
  | nil => simp only [row,polar,matrices,areas,List.length_nil,Rat.natCast_ofNat];grind
  | cons p l ih =>
    simp only [row,ih,polar,matrices,plus,areas,List.length_cons,Rat.natCast_add,
      Rat.natCast_ofNat,gap,delta,H.det];grind

theorem energyIdentity (ps : List Box) :
    energy ps=(matrices ps).det-ps.length*areas ps := by
  induction ps with
  | nil => simp only [energy,matrices,areas,List.length_nil,Rat.natCast_ofNat,H.det];grind
  | cons p l ih =>
    simp only [energy,sumRow,ih,polar,matrices,plus,areas,List.length_cons,Rat.natCast_add,
      Rat.natCast_ofNat,H.det];grind

theorem lower (ps : List Box)
    (p : ps.Pairwise (fun x y => 2≤gap (grid x) (grid y))) :
    (ps.length:Rat)*(ps.length-1:Rat)≤energy ps := by
  have f (x : Box) (l : List Box) (q : ∀ y∈l,2≤gap (grid x) (grid y)) :
      2*(l.length:Rat)≤row (grid x) l := by
    induction l with
    | nil => simp only [row,List.length_nil,Rat.natCast_ofNat];grind
    | cons a l ih =>
      rw [List.forall_mem_cons] at q
      have := ih q.2
      simp only [row,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat];grind
  induction ps with
  | nil => simp only [energy,List.length_nil,Rat.natCast_ofNat];grind
  | cons x l ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp p
    have := ih b;have := f x l a
    simp only [energy,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat];grind

def perimeter : List Box → Rat
| [] => 0
| p::ps => (X p:Rat)+Y p+Z p+perimeter ps
theorem perEq (ps : List Box) :
    perimeter ps=(matrices ps).s+(matrices ps).t+(matrices ps).r := by
  induction ps with
  | nil => simp only [perimeter,matrices,H.r];grind
  | cons p l ih =>
    obtain ⟨e,f,g,_⟩ := measurements p
    simp only [perimeter,ih,matrices,plus,H.r] at *;grind

theorem squareBound (h : H Rat) : 12*h.det≤(h.s+h.t+h.r)^2 := by
  have := Lean.Grind.OrderedRing.sq_nonneg (a:=h.s-h.t)
  have := Lean.Grind.OrderedRing.sq_nonneg (a:=h.s-h.r)
  have := Lean.Grind.OrderedRing.sq_nonneg (a:=h.t-h.r)
  have := Lean.Grind.OrderedRing.sq_nonneg (a:=h.v)
  unfold H.det H.r at *;grind
end Shape24
