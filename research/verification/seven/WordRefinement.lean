import CacheWords
open Sparse97 Pack104
namespace L105
set_option maxHeartbeats 2600000

def signed (w : W) : Word := ((w.1:Int)-w.2.1,w.2.2)
def sign (n : Nat) (b : Bool) : Int := if b then -(n:Int) else n

theorem blendEq (m : Nat) (b : Bool) (p q : W) :
    signed (blendW m b p q) = blend (sign m b) (signed p) (signed q) := by
  cases b <;> simp [signed,blendW,blend,mul,plus,sign,Nat.add_eq,Nat.mul_eq] <;> grind

theorem posEq (a : Int) (p q : W) :
    signed (pos a p q) = blend a (signed p) (signed q) := by
  unfold pos
  rw [blendEq]
  have e : sign a.natAbs (decide (a<0))=a := by unfold sign;split <;> simp_all <;> omega
  rw [e]

theorem doneEq (d : Layout) (p : W) : done d p = exactZero d (signed p) := by
  apply Bool.eq_iff_iff.mpr
  simp [done,exactZero,signed,Nat.blt_eq,Int.sub_eq_zero]
  grind

theorem turnEq (i : Nat) (f : Nat → W) : turn i f=f i := by cases i <;> rfl

theorem slotEq (d : Layout) (v i : Nat) : signed (slot d v i)=Chain105.slot d v i := by
  simp [slot,Chain105.slot]
  split <;> simp [signed,atI,bad] <;> rfl

theorem spotEq (d : Layout) (m : Mono) : signed (spot d m) = unitAt d m := by
  simp [spot,unitAt]
  split <;> simp [signed,atI,bad] <;> rfl

theorem upEq (d : Layout) (p : W) : signed (up d p)=Chain105.raised d (signed p) := by
  have f (x : Nat) : Nat.shiftLeft x d.bits = x*2^d.bits := Nat.shiftLeft_eq _ _
  simp [signed,up,f,Chain105.raised,Layout.base,Nat.one_shiftLeft]
  grind

theorem emptyEq : signed emptyW = nothing := rfl

theorem readEq (C : K) (i : Nat) : signed (readK C i) = pick (C.map signed) i := by
  induction C generalizing i with
  | nil => cases i <;> rfl
  | cons a t ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem lineZero (f : Nat → W) (s w : Nat) : signed (line f s 0 w)=nothing := rfl

theorem lineStep (f : Nat → W) (s n w : Nat) :
    signed (line f s (n+1) w) =
    if w=0 then nothing else
      blend (coeff s w) (signed (f (w%1024))) (signed (line f s n (w >>> (s+11)))) := by
  change signed (if Nat.beq w 0 then emptyW else
    blendW ((w >>> 11) % (1 <<< s)) (w.testBit 10) (turn (w%1024) f)
      (line f s n (w >>> (s+11)))) = _
  simp only [Nat.beq_eq,turnEq]
  split
  · exact emptyEq
  exact blendEq _ _ _ _

#print axioms lineStep
end L105
