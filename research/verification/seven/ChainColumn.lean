import PackedHorner
open Sparse97 Pack104
namespace Chain105
set_option maxHeartbeats 3000000
attribute [local simp] Rat.add_zero Rat.zero_add

/- Adjacent columns encode multiplication by the projection variable.
   The bound covers the coefficients, so it is unchanged by a shift. -/
def raised (d : Layout) (w : Word) : Word := ((d.base:Int)*w.1,w.2)

def Dual (d : Layout) (x : Point) (v : Nat) (w : Word) (y : Rat) :=
  Fits d x w y ∧ Fits d x (raised d w) (x v*y)

def slot (d : Layout) (v i : Nat) : Word :=
  if nameAt d (i+1) == shift [v] (nameAt d i)
  then ((↑(1 <<< (d.bits*i) : Nat):Int),1)
  else (0,d.base)

variable {d : Layout} {v : Nat} {x : Point} {u w : Word} {y z : Rat}

theorem dualZero (d : Layout) (x : Point) (v : Nat) : Dual d x v nothing 0 := by
  refine ⟨nothingFits,?_⟩
  simpa [raised,nothing] using (nothingFits (d:=d) (x:=x))

theorem dualSlot (d : Layout) (x : Point) (v i : Nat) :
    Dual d x v (slot d v i) (meaning d x i) := by
  unfold slot
  split
  · rename_i h
    constructor
    · intro _
      simpa only [basis,Layout.base,Nat.one_shiftLeft,Nat.pow_mul] using unit d.base (meaning d x) i
    intro _
    have e : meaning d x (i+1) = x v * meaning d x i := by
      simp [meaning,eq_of_beq h,shiftValue,mon]
    rw [←e]
    simpa only [basis,raised,Nat.pow_succ,Layout.base,Nat.one_shiftLeft,Nat.pow_mul,
      Int.natCast_mul,Int.mul_comm] using unit d.base (meaning d x) (i+1)
  exact ⟨fun h => (Nat.lt_irrefl _ h).elim,fun h => (Nat.lt_irrefl _ h).elim⟩

theorem dualBlend (h : Dual d x v u y) (g : Dual d x v w z) (a : Int) :
    Dual d x v (blend a u w) ((a:Rat)*y+z) := by
  have e : raised d (blend a u w) = blend a (raised d u) (raised d w) := by
    simp only [raised,blend,plus,mul,Prod.mk.injEq]
    grind
  refine ⟨blendFits h.1 g.1 a,?_⟩
  rw [e]
  exact replaced (blendFits h.2 g.2 a) (by grind)

def combine (d : Layout) (v s : Nat) : Nat → Nat → Word
 | 0,_ => nothing
 | n+1,w => if w=0 then nothing else
    blend (coeff s w) (slot d v (w%1024)) (combine d v s n (w >>> (s+11)))

theorem combineOk (d : Layout) (x : Point) (v s n w : Nat) :
    ∃y,Dual d x v (combine d v s n w) y := by
  induction n generalizing w with
  | zero => exact ⟨_,dualZero d x v⟩
  | succ n ih =>
    rw [combine]
    split
    · exact ⟨_,dualZero d x v⟩
    obtain ⟨_,h⟩ := ih (w >>> (s+11))
    exact ⟨_,dualBlend (dualSlot d x v (w%1024)) h (coeff s w)⟩

#print axioms combineOk
end Chain105
