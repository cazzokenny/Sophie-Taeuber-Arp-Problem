import Plus.BorderSize
open Poly Poly.Edge Rail20
namespace Border19
set_option maxHeartbeats 3300000
set_option linter.unusedSectionVars false
variable {p m : Nat} {s k t a b x y u v r z i j n w : Int} {ps ds : List Box} {q C D : Box} {c : Cell}


def gate (t : Int) (q : Box) := J (fun n => if t<n then 1 else 0) (swapZ q)

theorem gateSign (o : q.ok) (e : 0≤loss q) :
    0≤gate t q ∧ (0<loss q → t<q.f → 0<gate t q) := by
  simp only [Box.ok,gate,swapZ,J,loss,tip,bot] at *
  split <;> split <;> simp only [Int.zero_mul,Int.one_mul] <;> omega

theorem axisMoment (g : EqualGrid s p ps) (F : Int → Int) :
    agg (fun q => J F (swapZ q)) ps=J F (hex s) := by
  have w := Cut20.axesGrid 2 g
  have u := valuation (by have := g.side; simp only [Box.ok,hex];omega)
    w.ok w.cover F
  rw [←u]
  clear w u g
  induction ps with
  | nil => rfl
  | cons q l ih => rw [List.map_cons,agg,agg,ih];rfl

variable (H : Setup p m s k t ps)
include H

theorem capacity (h : q∈ps) (f : 0<loss q) : q.f≤t := by
  have j := axisMoment H.grid (fun n => if t<n then 1 else 0)
  change agg (gate t) (cap s k t::ps)=_ at j
  have i := levels H;have := short H
  have w : gate t (cap s k t)=s := by
    simp only [gate,cap,J,swapZ]
    rw [if_pos (by omega),if_neg (by omega)];grind
  have v : J (fun n => if t<n then 1 else 0) (hex s)=s := by
    simp only [J,hex]
    rw [if_pos (by omega),if_neg (by omega)];grind
  rw [agg,w,v] at j
  have e := (leAgg (F:=fun _ => 0) (G:=gate t) (ps:=ps) (fun _ u =>
    (gateSign (ok H u) (nonneg H u)).1)).2 (by rw [aggZero];omega) _ h
  have := (gateSign (t:=t) (ok H h) (nonneg H h)).2 f
  omega

theorem regular (h : q∈ps) (i : t<q.f) : (alongX q ∨ alongZ q) ∨ still q := by
  apply (sortBox (ok H h)).mp
  exact (H.sign _ h).resolve_right (fun z => (Int.not_le_of_gt i) (capacity H h z))

theorem capNotPara : ¬para (cap s k t) := by
  intro h
  have e := parZero (H.grid.ok _ (by simp [tiles])) h
  have := short H
  simp only [loss,bot,tip,cap] at e;omega

end Border19
