import Plus.RailAxis
open Poly Poly.Edge Contact Fork
open Two20
namespace Rail20
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z : Int} {ps : List Box} {q C D : Box}


structure Setting (p : Nat) (s k t : Int) (ps : List Box) (C D : Box) : Prop where
  g : EqualGrid s p ps
  e : exceptions ps=[C,D]
  cap : Caps C D k
  left : 0≤t
  right : t+k≤s
  top : C.d=s
  base : D.c= -s
  Cx : C.a=t-s
  Cz : C.f=t+k
  Dz : D.e=t-s
  Dx : D.b=t+k

def ramp (k t z : Int) := max 0 z - min k (max 0 (z-t))
def step (k t z : Int) := if 0≤z ∧ (z<t ∨ t+k≤z) then (1:Int) else 0
def rank (s k t : Int) (ps : List Box) (x z : Int) :=
  ramp k t z + sum (fun u => P ps u z) (-s) (x+s).toNat

variable (H : Setting p s k t ps C D)
include H

theorem topEdge (x z : Int) :
    C.ind (below x z)-C.ind (above x z)=
      if z-x=s ∧ t≤z ∧ z<t+k then 1 else 0 := by
  have := H.top;have := H.Cx;have := H.Cz;have := H.cap.south
  have := H.g.ok _ (inPair H.e).1
  simp only [Box.ind,Box.has,below,above] at *
  unfold Box.ok at this;grind

theorem baseEdge (x z : Int) :
    D.ind (below x z)-D.ind (above x z)=
      if z-x= -s ∧ t≤x ∧ x<t+k then -1 else 0 := by
  have := H.base;have := H.Dx;have := H.Dz;have := H.cap.north
  have := H.g.ok _ (inPair H.e).2
  simp only [Box.ind,Box.has,below,above] at *
  unfold Box.ok at this;grind

theorem curl (x z : Int) (a : -s≤x) (b : x<s) (u : -s≤z) (v : z<s) :
    P ps x z+Q ps (x+1) z-P ps x (z+1)-Q ps x z=
      (if z-x=s then step k t z else 0) - (if z-x= -s then step k t x else 0) := by
  rw [gridCurl H.g H.e,topEdge H,baseEdge H]
  have := H.g.side
  simp only [hex,below,above,Box.ind,Box.has,step]
  grind

theorem outerQ (a : x= -s ∨ x=s) (z : Int) : Q ps x z=0 := by
  have aux (L : List Box) (h : ∀ q∈L,q∈ps) : Q L x z=0 := by
    induction L with
    | nil => rfl
    | cons q L ih =>
      rw [List.forall_mem_cons] at h
      have := limits H.g h.1
      have b : vert x z q=0 := by
        simp only [vert,Box.ind,Box.has,above,alongZ];grind
      change vert x z q+Q L x z=0;rw [b,ih h.2];omega
  exact aux ps (fun _ m => m)

theorem outerP (a : x<z-s ∨ z+s≤x) : P ps x z=0 := by
  have aux (L : List Box) (h : ∀ q∈L,q∈ps) : P L x z=0 := by
    induction L with
    | nil => rfl
    | cons q L ih =>
      rw [List.forall_mem_cons] at h
      have := limits H.g h.1
      have b : horiz x z q=0 := by simp only [horiz,Box.ind,Box.has,below];grind
      change horiz x z q+P L x z=0;rw [b,ih h.2];omega
  exact aux ps (fun _ m => m)

omit H in
theorem first (s k t : Int) (ps : List Box) (z : Int) : rank s k t ps (-s) z=ramp k t z := by
  unfold rank;rw [show (-s+s).toNat=0 by omega,sum];omega

omit H in
theorem incX (a : -s≤x) (z : Int) (k t : Int) (ps : List Box) :
    rank s k t ps (x+1) z=rank s k t ps x z+P ps x z := by
  unfold rank
  rw [show (x+1+s).toNat=(x+s).toNat+1 by omega,sum]
  simp only [show -s+((x+s).toNat:Int)=x by omega];omega

theorem inc (x z : Int) (a : -s≤x) (b : x≤s) (u : -s≤z) (v : z<s) :
    rank s k t ps x (z+1)-rank s k t ps x z-Q ps x z=
      (if x≤z-s then step k t z else 0)+(if z+s<x then step k t (z+s) else 0) := by
  suffices w : ∀ n : Nat,-s+n≤s →
      rank s k t ps (-s+n) (z+1)-rank s k t ps (-s+n) z-Q ps (-s+n) z=
      (if -s+n≤z-s then step k t z else 0)+(if z+s< -s+n then step k t (z+s) else 0) by
    have h := w (x+s).toNat (by omega)
    rw [show -s+((x+s).toNat:Int)=x by omega] at h;exact h
  intro n hn
  induction n with
  | zero =>
    have := H.left;have := H.cap.pos;have := H.g.side
    rw [Int.natCast_zero,Int.add_zero,first,first,outerQ H (.inl rfl)]
    unfold ramp step;grind
  | succ n ih =>
    rw [Int.natCast_succ,←Int.add_assoc,incX (by omega),incX (by omega)]
    have w := ih (by omega)
    have e := curl H (-s+n) z (by omega) (by omega) u v
    by_cases h : z+s= -s+n
    · rw [←h] at e
      rw [←h] at w ⊢;grind
    grind
end Rail20
