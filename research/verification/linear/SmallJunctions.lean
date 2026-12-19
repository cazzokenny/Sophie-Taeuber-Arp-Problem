import CoreFour
import Via7
import Via8
import K7D700
import K7D701
import K7D702
import K8D700
import K8D701
import K8D702
import K8D703
open Poly HalfNet Net45 Dual69 Fan70 Batch79
namespace Blocks84
set_option maxHeartbeats 2800000

theorem sevenClear : ∀z∈Via7.samples,Direct z := by
  intro z m
  simp only [Via7.samples,List.mem_cons,List.mem_nil_iff,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact Cases79.K7D700.clear
  · exact Cases79.K7D701.clear
  exact Cases79.K7D702.clear

theorem eightClear : ∀z∈Via8.samples,Direct z := by
  intro z m
  simp only [Via8.samples,List.mem_cons,List.mem_nil_iff,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact Cases79.K8D700.clear
  · exact Cases79.K8D701.clear
  · exact Cases79.K8D702.clear
  exact Cases79.K8D703.clear

variable {s : Int} {ps : List Box} {c : Graph} {f : V → Box} {k : Nat}

theorem seven (g : Dissection s 7 ps) (d : Data s 7 ps c f) (h : c.nodes.length=4) :
    c.r=7 := by
  have t : c.r≠6 := discard (by unfold Floor69.Range;decide) g d
    (r:=6) rfl (by decide) Via7.proof sevenClear h
  have := alternative d h
  have := d.ranges.2.1
  omega

theorem eight (g : Dissection s 8 ps) (d : Data s 8 ps c f) (h : c.nodes.length=4) :
    c.r=8 := by
  have t : c.r≠7 := discard (by unfold Floor69.Range;decide) g d
    (r:=7) rfl (by decide) Via8.proof eightClear h
  have := alternative d h
  have := d.ranges.2.1
  omega

theorem allOuter (j : k=7 ∨ k=8) (g : Dissection s k ps) (d : Data s k ps c f)
    (h : c.nodes.length=4) : outerCount s ps=k ∧ innerCount s ps=0 := by
  have y : c.r=k := by
    rcases j with rfl|rfl
    · exact seven g d h
    exact eight g d h
  have := d.boundary
  have := d.ranges.2.2.1
  omega
#print axioms allOuter
end Blocks84
