import Plus.BorderCover
open Poly Poly.Edge Rail20
open Cut20
namespace Border19
set_option maxHeartbeats 3300000
set_option linter.unusedSectionVars false
variable {p m : Nat} {s k t a b x y u v r z i j n w : Int} {ps ds : List Box} {q C D : Box} {c : Cell}
variable {up : Bool}


/-- Horizontal cancellation, including subdivisions of a long edge.
Each integer x labels one unit edge at height y. -/
def seed (u a b x y : Int) : Int := if y=u ∧ a≤x ∧ x<b then 1 else 0
def flow (x y : Int) (q : Box) :=
  seed q.c (q.e-q.c) q.b x y - seed q.d q.a (q.f-q.d) x y

def Stream (u a b : Int) (ds : List Box) :=
  ∀ x y,agg (flow x y) ds=seed u a b x y

theorem flowCell (o : q.ok) (x y : Int) :
    flow x y q=q.ind (above x (x+y))-q.ind (below x (x+y)) := by
  simp only [Box.ok,flow,seed,Box.ind,Box.has,above,below] at *;grind

theorem flowList (o : ∀ q∈ps,q.ok) (x y : Int) :
    agg (flow x y) ps=mass (above x (x+y)) ps-mass (below x (x+y)) ps := by
  induction ps with
  | nil => rfl
  | cons q l ih =>
    rw [List.forall_mem_cons] at o
    rw [agg,ih o.2,flowCell o.1,mass,mass];omega

theorem flowRest (o : ∀ q∈ps,q.ok) (x y : Int) :
    agg (flow x y) (exceptions ps)=agg (flow x y) (rest ps) := by
  induction ps with
  | nil => rfl
  | cons q l ih =>
    rw [List.forall_mem_cons] at o
    specialize ih o.2
    unfold exceptions rest at *
    simp only [decide_not] at ih
    by_cases v : moves q
    · have i := (sortBox o.1).mpr (.inl v)
      simp [v,i,ih]
    by_cases h : para q
    · have r : still q := ((sortBox o.1).mp h).resolve_left v
      have e : flow x y q=0 := by unfold still at r;unfold flow seed;grind
      simp [v,h,agg,e,ih]
    simp [v,h,agg,ih]

theorem aggPerm {F : Box → Int} (h : ps.Perm ds) : agg F ps=agg F ds := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [agg,agg,ih]
  | swap => simp only [agg];omega
  | trans _ _ i j => exact i.trans j

theorem stepStream (h : Stream u a b ds) (f : ds.Perm (q::ps))
    (e : q.c=u) (l : q.e-q.c=a) (r : q.b=b) : Stream q.d q.a (q.f-q.d) ps := by
  intro x y
  specialize h x y;rw [aggPerm f,agg,flow,e,show q.e-u=a by omega,r] at h
  omega

variable (H : Setup p m s k t ps)
include H

theorem initial : Stream (-s) 0 k (exceptions ps) := by
  intro x y
  have a := short H;have b := levels H
  have z : (E s k t).ok := by simp only [E,Box.ok];omega
  rw [flowRest (fun _ h => ok H h),flowList (by
    intro q n;exact ok H (List.mem_filter.mp n |>.1)),restCover H,restCover H,←flowCell z]
  simp only [E,flow,seed];grind

end Border19
