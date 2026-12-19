import Plus.TrapScaled
open Poly Contact Fork
namespace Trap
set_option maxHeartbeats 2100000
variable {p m n i j : Nat} {r s t u : Rat}

/-- q is the width of the horizontal section at the junction, when
    its right endpoint is on the sloping boundary. -/
theorem sloping {q : Rat} (hp : IsPrime p) (lp : 11≤p) (w : 3*m<p)
    (N : n≤m) (I : 0<i) (J : 0<j) (S : j<n)
    (l : 0<s) (d : s<q) (h : q<u)
    (W : p*u=3*(m:Rat)) (R : 2*p*m*r=3*(m:Rat)^2+2*p*n)
    (a : p*s*(2*(r-q)+s)=6*(i:Rat))
    (b : p*(q^2-s^2)=6*(j:Rat)) : False := by
  have g := Rat.natCast_pos.mpr (show 0<m by omega)
  have v := Rat.natCast_pos.mpr (show 0<p by omega)
  have f := Rat.mul_pos v g
  apply scaled (U:=p*m*s) (V:=p*m*q) hp lp w N I J (by omega)
    (Rat.mul_pos f l) (Rat.mul_lt_mul_of_pos_left d f)
  · have e := Rat.mul_lt_mul_of_pos_left h f
    rw [show (p:Rat)*m*u=3*(m:Rat)^2 by rw [show (p:Rat)*m*u=p*u*m by grind,W];grind] at e
    exact e
  · have e := congrArg (fun z : Rat => p*(m:Rat)^2*z) a
    dsimp only at e
    rw [show 2*p*n+3*(m:Rat)^2=2*p*m*r by grind];grind
  · have e := congrArg (fun z : Rat => p*(m:Rat)^2*z) b
    dsimp only at e;grind

def FullY (p n : Nat) (u r : Rat) :=
  ∃ (s t : Rat) (i j : Nat), 0<s ∧ s<u ∧ 0<t ∧ s+t<r ∧ 0<i ∧ 0<j ∧ i+j<n ∧
    ((t≤r-u ∧ p*(u-s)*t=3*(i:Rat) ∧ p*s*(s+2*t)=6*(j:Rat)) ∨
     (r-u<t ∧ p*s*(2*t+s)=6*(i:Rat) ∧ p*((r-t)^2-s^2)=6*(j:Rat)))

def Base (p n : Nat) (r : Rat) :=
  ∃ (i : Nat) (z : Rat), 0<i ∧ i<n ∧ 0<z ∧ p*(r^2-z^2)=6*(i:Rat)

/-- Paper 14, Lemma 3 in normalized coordinates, with reflected rays identified. -/
theorem lemma3 (hp : IsPrime p) (lp : 11≤p) (w : 3*m<p) (N : n≤m)
    (W : p*u=3*(m:Rat)) (R : 2*p*m*r=3*(m:Rat)^2+2*p*n) :
    ¬ Base p n r ∧ ¬ FullY p n u r := by
  constructor
  · rintro ⟨i,z,l,d,x,y⟩
    exact baseCut hp lp w l d N R x y
  rintro ⟨s,t,i,j,l,d,x,y,I,J,S,⟨_,a,b⟩|⟨v,a,b⟩⟩
  · exact boxY hp lp w (.inr W) l d a b
  exact sloping (q:=r-t) hp lp w N I J (by omega) l (by grind) (by grind) W R
    (by rw [show r-(r-t)=t by grind];exact a) b

def BoxY (p m : Nat) :=
  ∃ (v s t : Rat) (i j : Nat), (v=1 ∨ p*v=3*(m:Rat)) ∧ 0<s ∧ s<v ∧ 0<t ∧
    p*(v-s)*t=3*(i:Rat) ∧ p*s*(s+2*t)=6*(j:Rat)

/-- Paper 05, inner. Each of the two children is quantified separately by n. -/
theorem inner (hp : IsPrime p) (lp : 11≤p) (w : 3*m<p) :
    ¬ BoxY p m ∧ ∀ n : Nat, n<m → ∀ r : Rat, 2*p*m*r=3*(m:Rat)^2+2*p*n → ¬Base p n r := by
  constructor
  · rintro ⟨v,s,t,i,j,W,l,d,_,a,b⟩
    exact boxY hp lp w W l d a b
  intro n N r R
  rintro ⟨i,z,l,d,x,y⟩
  exact baseCut hp lp w l d (by omega) R x y
#print axioms lemma3
#print axioms inner
end Trap
