import DigitBound
open Sparse97
namespace Pack104
set_option maxHeartbeats 1600000
attribute [local simp] Rat.add_zero Rat.zero_add

/- A hash is only a proposed index. Each monomial must be recovered
from the same dictionary at that index. Failed lookups saturate the
bound, so a nonzero multiple cannot enter an accepted identity. -/
structure Layout where
  bits : Nat
  modulus : Nat
  slots : Nat
  labels : Nat

def Layout.base (d : Layout) := 1 <<< d.bits

def label : Mono → Nat
 | [] => 0
 | a::l => a+1+8*label l

def decode : Nat → Nat → Mono
 | 0,_ => []
 | n+1,t => if t=0 then [] else (t%8-1)::decode n (t/8)

def place (d : Layout) (m : Mono) := (d.slots >>> (10*(label m%d.modulus))) % 1024

def nameAt (d : Layout) (i : Nat) := decode 10 ((d.labels >>> (30*i)) % 1073741824)

def meaning (d : Layout) (x : Point) : Vec := fun i => mon x (nameAt d i)

def unitAt (d : Layout) (m : Mono) : Word :=
 let i := place d m
 if nameAt d i == m then ((↑(1 <<< (d.bits*i) : Nat):Int),1) else (0,d.base)

def Fits (d : Layout) (x : Point) (w : Word) (y : Rat) :=
 w.2<d.base → Records d.base (meaning d x) w y

def exactZero (d : Layout) (w : Word) : Bool := w.2 < d.base && w.1 == 0

variable {d : Layout} {x : Point} {u w : Word} {y z : Rat}

theorem exactValue (h : Fits d x u y) (q : exactZero d u=true) : y=0 := by
  simp only [exactZero,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at q
  exact readZero (h q.1) q.1 q.2

theorem nothingFits : Fits d x nothing 0 := fun _ => empty

theorem unitFits (d : Layout) (x : Point) (m : Mono) :
    Fits d x (unitAt d m) (mon x m) := by
  unfold unitAt
  dsimp only
  split
  · rename_i e
    have j := eq_of_beq e
    intro _
    have t := unit d.base (meaning d x) (place d m)
    simp only [meaning,j] at t
    simpa only [basis,Layout.base,Nat.one_shiftLeft,Nat.pow_mul] using t
  intro h
  exact (Nat.lt_irrefl _ h).elim

theorem blendFits (h : Fits d x u y) (g : Fits d x w z) (a : Int) :
    Fits d x (blend a u w) ((a:Rat)*y+z) := by
  intro b
  change a.natAbs*u.2+w.2<d.base at b
  have t := g (by omega)
  by_cases e : a=0
  · simpa [e,blend,mul,plus] using t
  have l := Nat.le_mul_of_pos_left u.2 (Int.natAbs_pos.mpr e)
  exact merge (h (by omega)) t a

theorem replaced (h : Fits d x u y) (e : y=z) : Fits d x u z := e ▸ h

def image (d : Layout) (m : Mono) : Pol → Word
 | [] => nothing
 | (l,c)::p => blend c (unitAt d (shift m l)) (image d m p)

theorem imageFits (d : Layout) (x : Point) (m : Mono) (p : Pol) :
    Fits d x (image d m p) (mon x m*val x p) := by
  induction p with
  | nil => simpa [image,val] using (nothingFits (d:=d) (x:=x))
  | cons t p ih =>
    rcases t with ⟨l,c⟩
    have g := blendFits (unitFits d x (shift m l)) ih c
    rw [shiftValue] at g
    rw [image,val]
    exact replaced g (by grind)

theorem rowFits (d : Layout) (x : Point) (p : Pol) :
    Fits d x (image d [] p) (val x p) := by simpa [mon] using imageFits d x [] p

def byForm (d : Layout) (p : Pol) : Pol → Word
 | [] => nothing
 | (m,a)::q => blend a (image d m p) (byForm d p q)

theorem formFits (d : Layout) (x : Point) (p q : Pol) :
    Fits d x (byForm d p q) (val x q*val x p) := by
  induction q with
  | nil => simpa [byForm,val] using (nothingFits (d:=d) (x:=x))
  | cons t q ih =>
    rcases t with ⟨m,c⟩
    have g := blendFits (imageFits d x m p) ih c
    rw [byForm,val]
    exact replaced g (by grind)

#print axioms imageFits
#print axioms formFits
end Pack104
