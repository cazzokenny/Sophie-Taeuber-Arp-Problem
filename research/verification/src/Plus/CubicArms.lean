import Plus.CubicRange
open Poly
namespace Three
set_option maxHeartbeats 2500000

def first (m p : Nat) : Rat :=
  if p=11 ∨ p=17 then 9/(p*D m^2) else p*D m^2/9
def second (m p : Nat) : Rat := (m*D m)^2/p

structure Counts (m p : Nat) : Prop where
  min : 11≤p
  prime : IsPrime p
  lower : 3*m<p
  upper : p≤3*m+2

variable {p m : Nat}
theorem odd (h : Counts m p) : p%2=1 := by
  have l := h.min
  have := h.prime.2 2 (by decide) (by omega)
  omega

def Fits (R : Rat) := 9≤13*R ∧ R<1
theorem small (h : Counts m p) (s : m<7) :
    (m=3 ∧ p=11) ∨ (m=4 ∧ p=13) ∨ (m=5 ∧ p=17) ∨ (m=6 ∧ p=19) := by
  have := odd h;have := h.lower;have := h.upper;have := h.min;omega

theorem fits (h : Counts m p) : Fits (first m p) ∧ Fits (second m p) := by
  by_cases s : m<7
  · rcases small h s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals unfold Fits;decide +kernel
  have l := h.lower
  have r := h.upper
  have low := Rat.natCast_le_natCast.mpr (show 3*m≤p by omega)
  have high := Rat.natCast_le_natCast.mpr (show 7*p≤23*m by omega)
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at low high
  have ⟨a,b⟩ := range m (by omega)
  have c := Rat.mul_nonneg (show 0≤ (p:Rat)-3*m by grind) (sq (D m))
  have d := Rat.mul_nonneg (show 0≤ 23*(m:Rat)-7*p by grind) (sq (D m))
  have pm := Rat.natCast_pos.mpr (show 0<m by omega)
  have pp := Rat.natCast_pos.mpr (show 0<p by omega)
  constructor
  · unfold first Fits;rw [if_neg (by omega)]
    have w := Rat.div_mul_cancel (a:=(p:Rat)*D m^2) (show (9:Rat)≠0 by decide)
    constructor <;> grind
  unfold Fits second
  have u := Rat.mul_nonneg (show 0≤ 32*m*(D m)^2-75 by grind) (show 0≤(m:Rat) by grind)
  have v := Rat.mul_nonneg (show 0≤ 175-64*m*(D m)^2 by grind) (show 0≤(m:Rat) by grind)
  have w := Rat.div_mul_cancel (a:=((m:Rat)*D m)^2) (show (p:Rat)≠0 by grind)
  generalize hx : ((m:Rat)*D m)^2/p = x at w ⊢
  clear hx
  have U : 75*(m:Rat) ≤ 32*(x*p) := by
    rw [w];rw [show (32*m*D m^2-75)*(m:Rat)=32*((m:Rat)*D m)^2-75*m by grind] at u;grind
  have V : 64*(x*p) ≤ 175*(m:Rat) := by
    rw [w];rw [show (175-64*m*D m^2)*(m:Rat)=175*m-64*((m:Rat)*D m)^2 by grind] at v;grind
  constructor
  · by_cases t : 9≤13*(x)
    · exact t
    have := Rat.mul_pos (show 0<9-13*(x) by grind) pp
    grind
  by_cases t : x<1
  · exact t
  have := Rat.mul_nonneg (show 0≤x-1 by grind) (show 0≤(p:Rat) by grind)
  grind
#print axioms fits
end Three
