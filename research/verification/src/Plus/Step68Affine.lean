import Plus.Step68Flux
namespace Cut68
set_option maxHeartbeats 800000
variable {x y c k a b : Rat}

theorem prodInj (p : 0<k) (e : a*k=b*k) : a=b := by
  have h := Rat.mul_lt_mul_right (a:=a) (b:=b) p
  have g := Rat.mul_lt_mul_right (a:=b) (b:=a) p
  grind

theorem mid (h : x<y) : x < (x+y)/2 ∧ (x+y)/2 < y := by
  have e : (x+y)/2*2=x+y := Rat.div_mul_cancel (by decide)
  grind

-- Interpolation, including negative slopes. No completeness principle is used.
theorem root (p : x<y) (m : c+k*x<0) (n : 0<c+k*y) :
    ∃ u, x<u ∧ u<y ∧ c+k*u=0 := by
  let a := -(c+k*x)
  let b := c+k*y
  have pa : 0<a := by unfold a;grind
  have pb : 0<b := n
  have pos : 0<a+b := by grind
  let u := (x*b+y*a)/(a+b)
  have h : u*(a+b)=x*b+y*a := Rat.div_mul_cancel (by grind)
  refine ⟨u,(Rat.mul_lt_mul_right pos).mp ?_,(Rat.mul_lt_mul_right pos).mp ?_,
    prodInj pos ?_⟩
  · have := Rat.mul_pos (show 0<y-x by grind) pa;grind
  · have := Rat.mul_pos (show 0<y-x by grind) pb;grind
  rw [show (c+k*u)*(a+b) = c*(a+b)+k*(u*(a+b)) by grind,h]
  unfold a b;grind

theorem extendLeft (p : x<y) (h : ∀ u, x<u → u<y → 0≤c+k*u) :
    0≤c+k*x := by
  by_cases n : c+k*x<0
  · obtain ⟨a,b⟩ := mid p
    have q := h _ a b
    obtain ⟨z,i,j,e⟩ := root (c:=c-(c+k*x)/2) (k:=k) a
      (by have := mid n;grind) (by have := mid n;grind)
    have := h z i (by grind)
    have := mid n;grind
  grind

theorem extendRight (p : x<y) (h : ∀ u, x<u → u<y → 0≤c+k*u) :
    0≤c+k*y := by
  have k' := extendLeft (x:=-y) (y:=-x) (c:=c) (k:=-k) (by grind) (by
    intro u a b
    have := h (-u) (by grind) (by grind)
    grind)
  grind

structure Bar where
  y : Rat
  l : Rat
  r : Rat
  deriving DecidableEq, Repr

structure Tile where
  low : Bar
  high : Bar
  base : Rat
  shear : Rat
  w : Rat
  deriving DecidableEq, Repr

namespace Tile
def lo (i : Tile) := i.low.y
def hi (i : Tile) := i.high.y
def left (i : Tile) (u : Rat) := i.base+i.shear*u
def right (i : Tile) (u : Rat) := i.left u+i.w
def height (i : Tile) := i.hi-i.lo
def containsSide (i : Tile) (s : Bar) := s.l≤i.left s.y ∧ i.right s.y≤s.r
structure Good (i : Tile) : Prop where
  vert : i.lo<i.hi
  hor : 0<i.w
  bottom : i.containsSide i.low
  top : i.containsSide i.high

def within (i : Tile) (u : Rat) := i.lo<u ∧ u<i.hi
def closed (i : Tile) (u : Rat) := i.lo≤u ∧ u≤i.hi
def live (i : Tile) (u : Rat) := i.lo≤u ∧ u<i.hi
instance (i : Tile) (u : Rat) : Decidable (i.live u) := by unfold live;infer_instance

def apart (i j : Tile) := ∀ u, i.within u → j.within u →
    i.right u≤j.left u ∨ j.right u≤i.left u

variable {i j : Tile}
theorem noChange (f : i.Good) (g : j.Good) (h : i.apart j)
    (ix : i.closed x) (jx : j.closed x) (iy : i.closed y) (jy : j.closed y)
    (m : i.left x<j.left x) (n : j.left y<i.left y) : False := by
  have a : ∃ u, i.within u ∧ j.within u ∧ i.left u=j.left u := by
    unfold closed at ix jx iy jy
    unfold within left at *
    rcases (show x≤y ∨ y≤x from Rat.le_total) with p|p
    · obtain ⟨u,t,v,w⟩ := root (x:=x) (y:=y) (c:=i.base-j.base) (k:=i.shear-j.shear)
        (by grind) (by grind) (by grind)
      exact ⟨u,by grind⟩
    obtain ⟨u,t,v,w⟩ := root (x:=y) (y:=x) (c:=j.base-i.base) (k:=j.shear-i.shear)
      (by grind) (by grind) (by grind)
    exact ⟨u,by grind⟩
  obtain ⟨u,t,v,w⟩ := a
  have b := h u t v
  have := f.hor;have := g.hor
  unfold right at b;grind

theorem ordered (f : i.Good) (g : j.Good) (h : i.apart j)
    (ix : i.within x) (jx : j.within x) (iy : i.closed y) (jy : j.closed y)
    (p : i.right x≤j.left x) : i.right y≤j.left y := by
  have all (u : Rat) (a : i.within u) (b : j.within u) : i.right u≤j.left u := by
    rcases h u a b with l|r
    · exact l
    have := f.hor;have := g.hor
    unfold right at p r
    exact False.elim (noChange f g h (x:=x) (y:=u) (by unfold closed;unfold within at *;grind)
      (by unfold closed;unfold within at *;grind) (by unfold closed;unfold within at *;grind)
      (by unfold closed;unfold within at *;grind) (by grind) (by grind))
  let c := j.base-i.base-i.w
  let k := j.shear-i.shear
  have a (u : Rat) (v : i.within u) (w : j.within u) : 0≤c+k*u := by
    have := all u v w
    unfold c k;unfold right left at *;grind
  unfold within at ix jx;unfold closed at iy jy
  have q : 0≤c+k*y := by
    by_cases b : x=y
    · rw [←b];exact a _ ix jx
    rcases (show x≤y ∨ y≤x from Rat.le_total) with lt|lt
    · exact extendRight (x:=x) (by grind) (by intro u p q;apply a <;> unfold within <;> grind)
    exact extendLeft (y:=x) (by grind) (by intro u p q;apply a <;> unfold within <;> grind)
  unfold c k at q;unfold right left;grind
end Tile
end Cut68
