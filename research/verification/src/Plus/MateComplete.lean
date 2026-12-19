import Plus.MateFrame
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
open Cut20
open Join20
namespace Mate20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}

variable {N : Nat} {top : Bool} {d : Box}

variable {l : List Box} {P : Nat} {A B E₀ : Rat} {F₁ G₁ : Int → Rat}


def rect (x z : Int) (q : Box) := interval q.a q.b x * interval q.e q.f z
def extra (x z : Int) (q : Box) := rect x z q-q.ind (above x z)

theorem rectIf (x z : Int) (q : Box) :
    rect x z q=if q.a≤x ∧ x<q.b ∧ q.e≤z ∧ z<q.f then 1 else 0 := by
  unfold rect interval;grind

theorem restore (x z : Int) (l : List Box) :
    agg (rect x z) l=mass (above x z) l+agg (extra x z) l := by
  induction l with
  | nil => rfl
  | cons q l ih => rw [agg,mass,agg,ih,extra];omega

variable (H : Frame p N s k t ps C D)
include H

theorem restoredCorners (x z : Int) : agg (extra x z) (center ps)=extra x z C+extra x z D := by
  have h (l : List Box) (m : ∀ q∈l,q∈center ps) :
      agg (extra x z) l=agg (extra x z) (exceptions l) := by
    induction l with
    | nil => rfl
    | cons q l ih =>
      rw [List.forall_mem_cons] at m
      have j := ih m.2
      by_cases i : para q
      · have u := ((casesAt H m.1).resolve_right (by grind)).2
        have w : extra x z q=0 := by
          unfold still at u
          simp only [extra,rectIf,Box.ind,Box.has,above];grind
        have f : exceptions (q::l)=exceptions l := by simp [exceptions,i]
        rw [f,agg,w,j,Int.zero_add]
      have f : exceptions (q::l)=q::exceptions l := by simp [exceptions,i]
      rw [f,agg,agg,j]
  rw [h _ (fun _ m => m),centerExceptions H.grid,H.pair]
  simp [agg]

theorem triangleC (u : t-s≤x) (_v : x<t+k) (_w : t-s≤z) (l : z<t+k) :
    extra x z C=if s≤z-x then 1 else 0 := by
  have := H.coords;have := H.cap.south
  have a := H.spans;unfold StrictCaps at a
  simp only [extra,rectIf,Box.ind,Box.has,above];grind

theorem triangleD (_u : t-s≤x) (v : x<t+k) (w : t-s≤z) (_l : z<t+k) :
    extra x z D=if z-x< -s then 1 else 0 := by
  have := H.coords;have := H.cap.north
  have a := H.spans;unfold StrictCaps at a
  simp only [extra,rectIf,Box.ind,Box.has,above];grind

/-- In the (x,z) chart, replacing both pentagons by their bounding
rectangles gives a square with coverage exactly one on every unit cell. -/
theorem completed (u : t-s≤x) (v : x<t+k) (w : t-s≤z) (l : z<t+k) :
    agg (rect x z) (center ps)=1 := by
  rw [restore,H.cover,restoredCorners H,triangleC H u v w l,triangleD H u v w l]
  have := H.grid.side
  simp only [Box.ind,Box.has,coreBox,above];grind
end Mate20
