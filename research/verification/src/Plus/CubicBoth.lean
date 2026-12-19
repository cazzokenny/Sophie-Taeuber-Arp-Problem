import Plus.CubicArms
import Plus.TwoPower
open Poly Junction Peel
namespace Three
set_option maxHeartbeats 2400000
variable {p m : Nat}

theorem squared (m : Nat) :
    D m ^ 2 * 2^(2*(m/2)+2*(m/2))=↑((2*(B (2*(m/2)) (m/2):Int))^2:Int) := by
  have a := congrArg (fun x : Rat => x^2) (power (m/2))
  dsimp only at a
  rw [Exact.powSum]
  simp only [Rat.intCast_pow,Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_natCast]
  unfold D;grind

theorem twoArms (h : Counts m p) : Admissible (first m p) ∧ Admissible (second m p) := by
  have o := odd h
  have fr := primeFree h.prime
  have pp := Rat.natCast_pos.mpr (show 0<p by have := h.min;omega)
  have a := squared m
  generalize hx : (2*(B (2*(m/2)) (m/2):Int))^2 = t at a
  constructor
  · by_cases r : p=11 ∨ p=17
    · have l := h.lower; have u := h.upper
      rcases r with rfl|rfl
      · rw [show m=3 by omega]
        exact ⟨⟨11,3/11,rfl,by decide +kernel⟩,⟨11,0,243,fr,by decide +kernel⟩⟩
      rw [show m=5 by omega]
      exact ⟨⟨17,4/17,rfl,by decide +kernel⟩,⟨17,0,432,fr,by decide +kernel⟩⟩
    unfold first;rw [if_neg r]
    constructor
    · refine ⟨p,D m/3,by omega,?_⟩
      rw [Rat.intCast_natCast]
      have w := Rat.div_mul_cancel (a:=D m) (show (3:Rat)≠0 by decide)
      have u := Rat.div_mul_cancel (a:=p*D m^2) (show (9:Rat)≠0 by decide)
      grind
    refine ⟨p,2*(m/2)+2*(m/2),3*(p:Int)^2*t,fr,?_⟩
    simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat,Rat.intCast_natCast,←a]
    have u := Rat.div_mul_cancel (a:=p*D m^2) (show (9:Rat)≠0 by decide)
    rw [show (27:Rat)*((p:Rat)*D m^2/9)=3*(p*D m^2) by grind];grind
  unfold second
  have u := Rat.div_mul_cancel (a:=((m:Rat)*D m)^2) (show (p:Rat)≠0 by grind)
  constructor
  · refine ⟨p,(m:Rat)*D m/p,by omega,?_⟩
    rw [Rat.intCast_natCast]
    have w := Rat.div_mul_cancel (a:=(m:Rat)*D m) (show (p:Rat)≠0 by grind)
    apply canc pp;grind
  refine ⟨p,2*(m/2)+2*(m/2),27*(m:Int)^2*t,fr,?_⟩
  simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat,Rat.intCast_natCast,←a]
  rw [Rat.mul_assoc 27 _ (p:Rat),u];grind

def Cubic (R r : Rat) := 3*R*r^2*(1-r)=2*(1-2*r)
theorem counts (hp : IsPrime p) (lo : 11≤p) : Counts (p/3) p := by
  have := hp.2 3 (by omega) (by omega)
  exact ⟨lo,hp,by omega,by omega⟩
theorem obstruction (hp : IsPrime p) (lo : 11≤p) (r : Rat) :
    ¬Cubic (first (p/3) p) r ∧ ¬Cubic (second (p/3) p) r := by
  have c := counts hp lo
  obtain ⟨u,v⟩ := fits c
  obtain ⟨a,b⟩ := twoArms c
  exact ⟨noRoot a u.1 u.2 r,noRoot b v.1 v.2 r⟩
#print axioms obstruction
end Three
