import Plus.SquareFree
import Plus.Parity
open Poly Junction
namespace Three
set_option maxHeartbeats 1800000
/-- An odd rational square class cannot acquire odd order at two. -/
theorem parity {u v : Int} (ou : u%2=1) (ov : v%2=1) (x : Rat)
    (eq : 2*(u:Rat)=(v:Rat)*x^2) : False := by
  have e : x*(x.den:Rat)=x.num := by
    have h := x.num_divInt_den
    rw [Rat.divInt_eq_div,Rat.intCast_natCast] at h
    exact (congrArg (fun z : Rat => z * x.den) h).symm.trans
      (Rat.div_mul_cancel (by have := Rat.natCast_pos.mpr x.den_pos;grind))
  have a : 2*(u*((x.den:Int)*x.den))=v*(x.num*x.num) := by
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,←e];grind
  have d : x.num%2=0 := by
    by_cases z : x.num%2=1
    · have := Peel.oddmul _ _ ov (Peel.oddmul _ _ z z);omega
    omega
  have w : x.den%2=1 := by
    by_cases k : 2 ∣ x.den
    · have h := Nat.dvd_gcd (show 2 ∣ x.num.natAbs by omega) k
      rw [x.reduced] at h;omega
    omega
  have c := Peel.oddmul _ _ ou (Peel.oddmul _ _ (show (x.den:Int)%2=1 by omega)
    (show (x.den:Int)%2=1 by omega))
  have g : 4 ∣ v*(x.num*x.num) := by
    obtain ⟨t,h⟩ := (show 2 ∣ x.num by omega)
    refine ⟨v*t*t,?_⟩;rw [h];grind
  omega

def Admissible (R : Rat) : Prop :=
  (∃ (p : Int) (x : Rat), p%2=1 ∧ R=(p:Rat)*x^2) ∧
  (∃ (q e : Nat) (k : Int), Free q ∧ 27*R*(q:Rat)*2^e=k)

theorem oddDen {R : Rat} (h : Admissible R) {a : Int} {b : Nat} (co : a.natAbs.Coprime b)
    (eq : 2*(a:Rat)^2*(a-6*(b:Rat))=27*R*(b:Rat)^2*(a-3*(b:Rat))) : b%2=1 := by
  obtain ⟨p,x,op,rfl⟩ := h.1
  by_cases t : 2 ∣ b
  · have u : a%2=1 := by
      by_cases w : 2 ∣ a.natAbs
      · have g := Nat.dvd_gcd w t
        rw [co] at g;omega
      omega
    apply False.elim
    apply parity (u:=a*a*(a-6*b)) (v:=27*p*(a-3*b))
      (Peel.oddmul _ _ (Peel.oddmul _ _ u u) (by omega))
      (Peel.oddmul _ _ (Peel.oddmul _ _ rfl op) (by omega)) (x*b)
    simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_sub,Rat.intCast_ofNat]
    grind
  omega
#print axioms oddDen
end Three
