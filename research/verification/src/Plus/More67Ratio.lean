import Plus.More67Common
import Plus.More67Window
namespace More67
open Narrow Count15
set_option maxHeartbeats 1600000
variable {N k j t h u v D E o : Nat}

theorem fallLe (h t : Nat) : fall (h-1) t≤fall h t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => rw [fall,fall];exact Nat.mul_le_mul ih (by omega)

theorem numPos (kp : 0<k) (h₁ : 2*t≤h) : 0<num k h t :=
  Nat.mul_pos kp (fallPos (by omega))

theorem denPos (h₁ : 2*t≤h) : 0<den h t := fallPos (by omega)

theorem capLoss (h : k≤1700000) : k^3*cancellation≤2^172 :=
  Nat.le_trans (Nat.mul_le_mul_right cancellation (Nat.pow_le_pow_left h 3)) (by decide +kernel)

def binWidth (N t : Nat) := 4^t*choose N t

theorem evenWidth (n t : Nat) : 2^t * fall (2*n) t=fac t * binWidth n t := by
  rw [evenEq,downEq,←Nat.mul_assoc,←Nat.mul_pow]
  unfold binWidth
  rw [show 2*2=4 by decide];ac_rfl

theorem binWidthPos (p : t≤N) : 0<binWidth N t := by
  have l : 0<2^t*fall (2*N) t := Nat.mul_pos (Nat.pow_pos (by decide)) (fallPos (by omega))
  rw [evenWidth] at l;exact Nat.pos_of_mul_pos_left l

theorem compress (p : t≤N) (a : o+1=2*N ∨ o=2*N+1) :
    ∃w,0<w ∧ fall o t * binWidth N t=w*fall (2*N) t := by
  have d : fac t∣2^t*fall o t := by
    rcases a with e|e
    · rw [show o=2*N-1 by omega];exact oddDvd p
    rw [show o=2*(N+1)-1 by omega];exact oddDvd (by omega)
  obtain ⟨w,j⟩ := d
  have pos : 0<2^t*fall o t := Nat.mul_pos (Nat.pow_pos (by decide)) (fallPos (by omega))
  rw [j] at pos
  refine ⟨w,Nat.pos_of_mul_pos_left pos,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0<2^t from Nat.pow_pos (by decide))
  calc
    _ = fac t*w*binWidth N t := by rw [←Nat.mul_assoc,j]
    _ = _ := by rw [show 2^t*(w*fall (2*N) t)=w*(2^t*fall (2*N) t) by ac_rfl,evenWidth];ac_rfl

theorem evenRisk (kp : 0<k) (cap : k≤1700000) (p : t≤N) (nl : 0<N)
    (A : Apex (num k (2*N) t) (den (2*N) t) k j u v D E) :
    Risk N j t (k*v) u v D (2*N-1) := by
  have x := A.cross
  unfold num den at x
  refine ⟨p,by have := A.index;omega,Nat.mul_pos kp A.vp,.inl (by omega),A.cop,A.first,?_,?_⟩
  · refine ⟨u*E,?_⟩
    rw [←x];ac_rfl
  obtain ⟨w,pw,f⟩ := compress (o:=2*N-1) p (.inl (by omega))
  have m : num k (2*N) t*binWidth N t=k*w*den (2*N) t := by
    unfold num den;rw [Nat.mul_assoc,f,Nat.mul_assoc]
  have y := (A.upper (numPos kp (by omega)) (Nat.mul_pos kp pw) (binWidthPos p) m).2
  rw [Nat.mul_pow]
  calc
    _ ≤ k^3*(binWidth N t*cancellation) := Nat.mul_le_mul_left _ y
    _ = k^3*cancellation*binWidth N t := by ac_rfl
    _ ≤ 2^172*binWidth N t := Nat.mul_le_mul_right _ (capLoss cap)
    _ = _ := by unfold binWidth;ac_rfl

theorem oddRisk (kp : 0<k) (cap : k≤1700000) (p : t≤N)
    (A : Apex (num k (2*N+1) t) (den (2*N+1) t) k j u v D E) :
    Risk N (j+1) t u u v E (2*N+1) := by
  have x := A.cross
  have := A.index
  unfold num den at x
  rw [Nat.add_sub_cancel] at x
  refine ⟨p,by omega,A.up,.inr rfl,A.cop,A.second,?_,?_⟩
  · refine ⟨k*(v*D),?_⟩
    rw [Nat.mul_comm (u*E),←x];ac_rfl
  obtain ⟨w,pw,f⟩ := compress (o:=2*N+1) p (.inr rfl)
  have m : num k (2*N+1) t*w=k*binWidth N t*den (2*N+1) t := by
    unfold num den;rw [Nat.add_sub_cancel,Nat.mul_assoc,Nat.mul_assoc k (binWidth N t),
      Nat.mul_comm (binWidth N t),f,Nat.mul_comm (fall (2*N) t)]
  have y := (A.upper (numPos kp (by omega)) (Nat.mul_pos kp (binWidthPos p)) pw m).1
  calc
    _ ≤ k^2*(k*binWidth N t*cancellation) := y
    _ = k^3*cancellation*binWidth N t := by rw [Nat.pow_succ k 2];ac_rfl
    _ ≤ 2^172*binWidth N t := Nat.mul_le_mul_right _ (capLoss cap)
    _ = _ := by unfold binWidth;ac_rfl
end More67
