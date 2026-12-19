import Plus.Step68Width
namespace Cut68
open Tile
set_option maxHeartbeats 1200000
variable {l : List Tile} {a b : Bar} {x y : Rat} {i j : Tile}

def part (i : Tile) (y : Rat) (j : Tile) : Rat :=
  if j.live y ∧ j.right y≤i.left y then j.w else 0
def toLeft (i : Tile) (x y : Rat) (s : Bar) : Rat :=
  if x<s.y ∧ s.y≤y ∧ s.r≤i.left s.y then 1 else 0
def place (l : List Tile) (i : Tile) := tot l (part i i.lo)

theorem closeOfLive (h : i.live x) : i.closed x := by unfold live at h;unfold closed;grind
theorem closeOfWithin (h : i.within x) : i.closed x := by unfold within at h;unfold closed;grind
theorem during (d : i.live x) (e : i.live y) {z : Rat} (a : x<z) (b : z≤y) :
    i.within z := by unfold live at *;unfold within;grind

theorem bankLow (p : Family l) (m : i∈l) (n : j∈l) (d : i.live x) (e : i.live y)
    (u : x<j.lo) (v : j.lo≤y) {z : Rat} (f : i.live z) (g : j.live z) :
    j.right z≤i.left z ↔ j.low.r≤i.left j.lo := by
  have h := during d e u v
  have t : j.closed j.lo := closeOfLive (startLive p n)
  exact (sameSide p n m g f t (closeOfWithin h)).trans (onBank p m n h (.inl rfl))

theorem bankHigh (p : Family l) (m : i∈l) (n : j∈l) (d : i.live x) (e : i.live y)
    (u : x<j.hi) (v : j.hi≤y) {z : Rat} (f : i.live z) (g : j.live z) :
    j.right z≤i.left z ↔ j.high.r≤i.left j.hi := by
  have h := during d e u v
  have t : j.closed j.hi := by have := (p.individual j n).vert;unfold closed;grind
  exact (sameSide p n m g f t (closeOfWithin h)).trans (onBank p m n h (.inr rfl))

-- A tile which starts and ends between the two sections contributes twice.
-- In particular it may not be dropped before checking both signs.
theorem localEvent (p : Family l) (m : i∈l) (n : j∈l)
    (d : i.live x) (e : i.live y) (r : x≤y) :
    part i y j - part i x j=j.w*(toLeft i x y j.low-toLeft i x y j.high) := by
  have v := (p.individual j n).vert
  unfold part toLeft
  by_cases f : j.live x
  · by_cases g : j.live y
    · have := sameSide p n m f d (closeOfLive g) (closeOfLive e)
      unfold live lo hi at *;grind
    have t := bankHigh p m n d e (by unfold live at *;grind) (by unfold live at *;grind) d f
    unfold live lo hi at *;grind
  by_cases g : j.live y
  · have t := bankLow p m n d e (by unfold live at *;grind) (by unfold live at *;grind) e g
    unfold live lo hi at *;grind
  by_cases q : x<j.lo ∧ j.hi≤y
  · have c : i.live j.lo := by unfold live at *;grind
    have t := bankLow p m n d e q.1 (by grind) c (startLive p n)
    have u := bankHigh p m n d e (by grind) q.2 c (startLive p n)
    unfold live lo hi at *;grind
  unfold live lo hi at *;grind

theorem fixed (p : Network l a b) (m : i∈l) (e : i.live y) :
    place l i=tot l (part i y) := by
  have d := startLive p.toFamily m
  have h := e.1
  have z : test low high w l (toLeft i i.lo y)=0 := by
    apply conserve
    intro c r
    have u := bounds p m
    have v := e.2
    apply p.interior c <;> unfold toLeft at r <;> split at r <;> grind
  have t : tot l (part i y)-place l i=test low high w l (toLeft i i.lo y) := by
    unfold place
    rw [←diff]
    exact rewriteSum fun j n => localEvent p.toFamily m n d e h
  grind

theorem internal (p : Network l a b) (m : i∈l) :
    0≤place l i ∧ place l i+i.w≤flux l a := by
  let u := i.lo
  have d : i.live u := startLive p.toFamily m
  have r := occupied p m d
  have e : width l u=flux l a := by rw [widthCycle p,if_pos ⟨r.1,r.2.1⟩]
  rw [fixed p m d,←e]
  constructor
  · apply nonneg;intro j n
    have := (p.individual j n).hor;unfold part;split <;> grind
  apply gap m
  · intro j n;have := (p.individual j n).hor
    unfold part;grind
  have := (p.individual i m).hor
  unfold part right;grind

theorem orderedPlace (p : Network l a b) (m : i∈l) (n : j∈l) (d : i.live y)
    (e : j.live y) (h : i.right y≤j.left y) : place l i+i.w≤place l j := by
  rw [fixed p m d,fixed p n e]
  apply gap m
  · intro k mk
    have := (p.individual k mk).hor
    have := (p.individual i m).hor
    unfold part;unfold right at *;grind
  have := (p.individual i m).hor
  unfold part;unfold right at *;grind

theorem orderIff (p : Network l a b) (m : i∈l) (n : j∈l) (d : i.live y) (e : j.live y) :
    i.right y≤j.left y ↔ place l i+i.w≤place l j := by
  refine ⟨orderedPlace p m n d e,?_⟩
  intro h
  have := (p.individual i m).hor;have := (p.individual j n).hor
  have k : i≠j := by grind
  rcases compare p.toFamily m n k d e with t|t
  · exact t
  have := orderedPlace p n m e d t;grind
end Cut68
