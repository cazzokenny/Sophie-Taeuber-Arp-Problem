import Plus.Gate66Mod
open Ring65
namespace Gate66
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

abbrev Ratios := List (Int × Int)
def Hits (out : Ratios) (x y : Int) :=
  ∃r∈out,x*r.2=y*r.1

/-- A nonzero modulus is a root exclusion certificate. A zero modulus
is reserved for a linear factor, including a named exceptional ratio. -/
structure Part where
  A : Int
  l : List Int
  modulus : Nat
  inv : Nat

def Part.ok (out : Ratios) (r : Part) : Bool :=
  if r.modulus == 0 then
    match r.l with
    | [b] => decide (0<r.A ∧ (0≤b ∨ b≤ -2*r.A ∨ (-b,r.A)∈out))
    | _ => false
  else testMod r.modulus r.inv r.A r.l

variable {x y : Int} {r : Part} {out : Ratios} {l : List Part}

theorem partSound (h : Part.ok out r = true) (p : 0<x) (q : 0<y) (u : x<2*y)
    (z : hom r.A x y r.l=0) : Hits out x y := by
  unfold Part.ok at h
  split at h
  · split at h
    next b t =>
      rw [decide_eq_true_eq] at h
      rw [t,hom,hom,List.length_nil,Int.pow_one] at z
      obtain ⟨m,s|s|s⟩ := h
      · have := Int.mul_pos p m
        have := Int.mul_nonneg s (Int.le_of_lt q)
        omega
      · have g := Int.mul_le_mul_of_nonneg_right s (Int.le_of_lt q)
        have j := Int.mul_lt_mul_of_pos_right u m
        rw [show -2*r.A*y= -(2*y*r.A) by grind] at g
        omega
      · exact ⟨_,s,by dsimp;grind⟩
    next => contradiction
  exact (noMod p q h z).elim

def totalDeg : List Part → Nat
  | [] => 0
  | r::l => r.l.length+totalDeg l

def joined : List Part → Packet
  | [] => pc 1
  | r::l => prodP (lp r.A r.l) (joined l)

def atPoint (x y : Int) : List Part → Int
  | [] => 1
  | r::l => hom r.A x y r.l*atPoint x y l

theorem joinedTracks (x y : Int) (l : List Part) :
    Tracks x y (totalDeg l) (atPoint x y l) (joined l) := by
  induction l with
  | nil => exact tc _ _ _
  | cons r l ih => exact tm (tl x y r.A r.l) ih

theorem joinSound (h : l.all (Part.ok out) = true)
    (p : 0<x) (q : 0<y) (u : x<2*y) (z : atPoint x y l=0) : Hits out x y := by
  induction l with
  | nil => simp [atPoint] at z
  | cons r l ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    rcases Int.mul_eq_zero.mp z with e|e
    · exact partSound h.1 p q u e
    · exact ih h.2 e

structure Cert where
  shift : Nat
  scale : Int
  parts : List Part

def verifies (d : Nat) (t : Packet) (out : Ratios) (c : Cert) : Bool :=
  !(c.scale == 0) && Nat.ble (c.shift+totalDeg c.parts) d &&
    fits t (scaleP c.scale c.shift (joined c.parts)) && c.parts.all (Part.ok out)

theorem sound {c : Cert} {d : Nat} {t : Packet}
    (ok : verifies d t out c=true) (p : 0<x) (q : 0<y) (u : x<2*y)
    (z : Tracks x y d 0 t) : Hits out x y := by
  simp only [verifies,Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne,Nat.ble_eq] at ok
  obtain ⟨⟨⟨n,f⟩,a⟩,b⟩ := ok
  have e := tp c.scale c.shift (d-(c.shift+totalDeg c.parts)) (joinedTracks x y c.parts)
  rw [show c.shift+(d-(c.shift+totalDeg c.parts))+totalDeg c.parts=d by omega] at e
  have eq := same z e a
  have nz {v : Int} (r : 0<v) (k : Nat) : v^k≠0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Int.pow_succ];exact Int.mul_ne_zero ih (by omega)
  exact joinSound b p q u ((Int.mul_eq_zero.mp eq.symm).resolve_left (Int.mul_ne_zero
    (Int.mul_ne_zero n (nz p _)) (nz q _)))

theorem deny {c : Cert} {d : Nat} {t : Packet}
    (ok : verifies d t [] c=true) : Obligation d t := by
  intro x y q p u h
  obtain ⟨_,e,_⟩ := sound ok p q u h
  contradiction
#print axioms sound
#print axioms deny
end Gate66
