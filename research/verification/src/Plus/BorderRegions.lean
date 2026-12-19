import Plus.BorderLower
open Poly Poly.Edge Rail20
open Cut20
namespace Border19
set_option maxHeartbeats 3300000
set_option linter.unusedSectionVars false
variable {p m : Nat} {s k t a b x y u v r z i j n w : Int} {ps ds : List Box} {q C D : Box} {c : Cell}
variable {up : Bool}


def U (s k : Int) : Box := ⟨k-s,s,0,s,k,s⟩
def V (s k : Int) : Box := ⟨k,s,-s,0,k-s,s⟩
def E (s k t : Int) : Box := ⟨-s,k,-s,t+s,-s,t⟩
def rest (ps : List Box) := ps.filter (fun q => decide (¬moves q))

theorem splitCell (c : Cell) :
    (c=above (c.z-c.y) c.z ∧ c=above c.x (c.x+c.y)) ∨
    (c=below (c.z-c.y-1) c.z ∧ c=below c.x (c.x+c.y+1)) := by
  rcases c with ⟨x,y,z,l,h⟩
  simp [above,below];omega

variable (H : Setup p m s k t ps)
include H

theorem onUpper (n : q∈ps) (v : q.has c) : (U s k).has c ↔ alongZ q := by
  have i := c.low;have j := c.high
  have b := bounds H n
  constructor
  · intro h
    obtain ⟨d,m,w,a,r⟩ := topRun H (y:=c.y) (z:=c.z) h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
    have f : d.has c := by
      rcases splitCell c with f|f
      · exact f.1.symm ▸ r
      · exact f.1.symm ▸ a
    rw [tailUnique H n m v f];exact w
  intro w
  have := topBound H n w
  simp only [U,Box.has] at v ⊢;omega

theorem onLower (n : q∈ps) (v : q.has c) : (V s k).has c ↔ alongX q := by
  have i := c.low;have j := c.high
  have b := bounds H n
  constructor
  · intro h
    obtain ⟨d,m,w,a,r⟩ := lowerRun H (x:=c.x) (y:=c.y) h.1 h.2.1 h.2.2.1 h.2.2.2.1
    have f : d.has c := by
      rcases splitCell c with f|f
      · exact f.2.symm ▸ r
      · exact f.2.symm ▸ a
    rw [tailUnique H n m v f];exact w
  intro w
  have := bottomBound H n w
  simp only [V,Box.has] at v ⊢;omega

theorem onRest (n : q∈ps) (v : q.has c) : (E s k t).has c ↔ ¬moves q := by
  have i := c.low;have j := c.high
  have b := bounds H n
  have a := outside H n v
  have u := onUpper H n v
  have l := onLower H n v
  have := levels H;have := short H
  rw [moves,←u,←l]
  simp only [U,V,E,Box.has,cap] at v a ⊢;omega

theorem restBounds (n : q∈ps) (w : ¬moves q) :
    -s≤q.a ∧ q.b≤k ∧ -s≤q.c ∧ q.d≤t+s ∧ -s≤q.e ∧ q.f≤t :=
  Junction.coordinates (q:=E s k t) (ok H n) (fun _ h => (onRest H n h).mpr w)

theorem assemble (h : 3≤m) : Join20.Assembly p m s k 0 (tiles s k t ps) := by
  have b := short H;have a := H.size;have := levels H
  refine ⟨H.grid,h,by omega,H.unit,b.1,by omega,by omega,?_⟩
  intro q n
  rcases List.mem_cons.mp n with rfl|n
  · left
    refine ⟨fun v => capNotPara H ((sortBox (H.grid.ok _ (by simp [tiles]))).mpr (.inl v)),?_⟩
    simp only [Core,cap];omega
  by_cases w : moves q
  · right;rcases w with w|w
    · exact .inl ⟨w,.inr (by have := bottomBound H n w;omega)⟩
    · exact .inr ⟨w,.inr (by have := topBound H n w;omega)⟩
  left;refine ⟨w,?_⟩
  have := restBounds H n w;unfold Core;omega

end Border19
