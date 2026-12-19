import Plus.StepLawEverywhere
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 6500000
set_option maxRecDepth 16384
variable {i j : Int} {t : Ticket} {p : Nat}

/-- The parity of the valuation of a product of three squarefree entries. -/
def bit (q x : Int) : Nat := if q∣x then 1 else 0
def oddAt (q a b c : Int) := (bit q a+bit q b+bit q c)%2

/-- In the coordinate divided by 6p, the product class is 6p.
Slot 0, 1, 2 or 3 puts p on the first, second, third or all three entries. -/
def Admissible (t : Ticket) : Prop :=
  t.a∈classes ∧ t.b∈classes ∧ t.c∈[1,2,3,6] ∧ t.slot∈[0,1,2,3] ∧
    0<t.a*t.b ∧ oddAt 2 t.a t.b t.c=1 ∧ oddAt 3 t.a t.b t.c=1

theorem deckIff (t : Ticket) : t∈deck ↔ Admissible t := by
  constructor
  · have g : ∀ u ∈ deck, u.a∈classes ∧ u.b∈classes ∧ u.c∈[1,2,3,6] ∧ u.slot∈[0,1,2,3] ∧
        0<u.a*u.b ∧ oddAt 2 u.a u.b u.c=1 ∧ oddAt 3 u.a u.b u.c=1 := by decide +kernel
    exact g _
  have h : ∀ a∈classes, ∀ b∈classes, ∀ c∈([1,2,3,6]:List Int), ∀ m∈([0,1,2,3]:List Nat),
      0<a*b → oddAt 2 a b c=1 → oddAt 3 a b c=1 → Ticket.mk a b c m∈deck := by
    decide +kernel
  rintro ⟨u,v,w,s,d,e,f⟩
  exact h _ u _ v _ w _ s d e f

def RealTest (p : Nat) (i j : Int) (t : Ticket) :=
  ∃ x : Int, 0<t.d p*x ∧ 0<t.e p*(x+2*i) ∧ 0<t.f p*(x+2*(i+j))

theorem atInfinity (k : Parameters p i j) (g : t∈deck) : RealTest p i j t := by
  have signs : ∀ u ∈ deck, (0<u.a ∧ 0<u.b ∨ u.a<0 ∧ u.b<0) ∧ 0<u.c := by decide +kernel
  have l := k.large;have := k.il;have := k.jl
  have pos (a : Int) (m n : Nat) (w : 0<a) : 0<attach a m n p := by
    unfold attach;split
    · exact Int.mul_pos w (by omega)
    exact w
  have neg (a : Int) (m n : Nat) (w : a<0) : attach a m n p<0 := by
    unfold attach;split
    · exact Int.mul_neg_of_neg_of_pos w (by omega)
    exact w
  rcases signs _ g with ⟨⟨a,b⟩|⟨a,b⟩,c⟩
  · exact ⟨1,Int.mul_pos (pos _ _ _ a) (by omega),Int.mul_pos (pos _ _ _ b) (by omega),
      Int.mul_pos (pos _ _ _ c) (by omega)⟩
  exact ⟨-2*i-j,Int.mul_pos_of_neg_of_neg (neg _ _ _ a) (by omega),
    Int.mul_pos_of_neg_of_neg (neg _ _ _ b) (by omega),Int.mul_pos (pos _ _ _ c) (by omega)⟩
end Local05
