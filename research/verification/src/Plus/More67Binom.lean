import Plus.More67Prefix
namespace More67
set_option maxHeartbeats 1400000
variable {n t h v : Nat}

def down (n : Nat) : Nat → Nat
  | 0 => 1
  | t+1 => down n t*(n-t)

def choose : Nat → Nat → Nat
  | _,0 => 1
  | 0,_+1 => 0
  | n+1,t+1 => choose n t + choose n (t+1)

theorem downShift (n t : Nat) : down (n+1) (t+1) = (n+1)*down n t := by
  induction t with
  | zero => simp [down]
  | succ t ih =>
    rw [down,ih,down,show n+1-(t+1)=n-t by omega,Nat.mul_assoc]

theorem downKill (lt : n<t) : down n t=0 := by
  cases t with
  | zero => omega
  | succ t => rw [down,Nat.sub_eq_zero_of_le (by omega),Nat.mul_zero]

theorem downEq (n t : Nat) : down n t=fac t*choose n t := by
  induction n generalizing t with
  | zero =>
    cases t with
    | zero => rfl
    | succ t => rw [downKill (by omega),choose,Nat.mul_zero]
  | succ n ih =>
    cases t with
    | zero => simp [down,fac,choose]
    | succ t =>
      rw [downShift,choose,Nat.mul_add,←ih,fac,show fac t*(t+1)*choose n t=
        (t+1)*(fac t*choose n t) by ac_rfl,←ih,down.eq_2 n t]
      by_cases l : t≤n
      · calc
          _ = ((t+1)+(n-t))*down n t := by rw [show t+1+(n-t)=n+1 by omega]
          _ = _ := by rw [Nat.add_mul,Nat.mul_comm (n-t)]
      rw [downKill (by omega : n<t)];simp

theorem chooseBound (n t : Nat) : choose n t ≤ 2^n := by
  induction n generalizing t with
  | zero => cases t <;> simp [choose]
  | succ n ih =>
    cases t with
    | zero => rw [choose];exact Nat.pow_pos (by decide)
    | succ t =>
      rw [choose,Nat.pow_succ]
      have := ih t;have := ih (t+1);omega

theorem downBound (n t : Nat) : down n t ≤ n^t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => rw [down,Nat.pow_succ];exact Nat.mul_le_mul ih (by omega)

theorem downCat (l : t≤n) : down n t*fac (n-t)=fac n := by
  induction t with
  | zero => simp [down]
  | succ t ih =>
    rw [down,Nat.mul_assoc,show (n-t)*fac (n-(t+1))=fac (n-t) by
      have u : n-t=n-(t+1)+1 := by omega
      rw [u,fac,Nat.mul_comm]]
    exact ih (by omega)

theorem fallShift (h t : Nat) : fall (h+2) (t+1) = (h+2)*fall h t := by
  induction t with
  | zero => simp [fall]
  | succ t ih =>
    rw [fall,ih,fall,show h+2-2*(t+1)=h-2*t by omega,Nat.mul_assoc]

theorem evenEq (n t : Nat) : fall (2*n) t=2^t*down n t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [fall,ih,Nat.pow_succ,down,←Nat.mul_sub];ac_rfl

theorem fullSplit (n : Nat) :
    fac (2*n) = 2^n*fac n*fall (2*n-1) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega,fac,fac,ih,Nat.pow_succ,fac]
    have f : fall (2*n+2-1) (n+1) = (2*n+1)*fall (2*n-1) n := by
      cases n with
      | zero => rfl
      | succ n =>
        have e : 2*(n+1)+2-1=2*(n+1)-1+2 := by omega
        rw [e,fallShift,show 2*(n+1)-1+2=2*(n+1)+1 by omega]
    rw [f];grind

theorem oddTop (n : Nat) : 2^n * fall (2*n-1) n=fac n * choose (2*n) n := by
  apply Nat.eq_of_mul_eq_mul_right (facPos n)
  have h := downCat (t:=n) (n:=2*n) (by omega)
  rw [downEq,show 2*n-n=n by omega,fullSplit] at h
  rw [h];ac_rfl

theorem oddDvd (l : t≤n) : fac t∣2^t*fall (2*n-1) t := by
  induction n generalizing t with
  | zero => rw [show t=0 by omega];exact Nat.one_dvd _
  | succ n ih =>
    cases t with
    | zero => exact Nat.one_dvd _
    | succ t =>
      by_cases h : t=n
      · subst t;rw [oddTop];exact Nat.dvd_mul_right _ _
      have p : t+1≤n := by omega
      have eq : 2*(n+1)-1=2*n-1+2 := by omega
      have step : 2^(t+1)*fall (2*(n+1)-1) (t+1) =
          2^(t+1)*fall (2*n-1) (t+1) + 2^t*fall (2*n-1) t*(t+1)*4 := by
        rw [eq,fallShift,fall.eq_2 (2*n-1) t,Nat.pow_succ]
        have d : 2*n-1+2=(2*n-1-2*t)+2*(t+1) := by omega
        rw [d];grind
      rw [step]
      apply Nat.dvd_add (ih p)
      apply Nat.dvd_mul_right_of_dvd
      rw [fac]
      exact Nat.mul_dvd_mul_right (ih (by omega : t≤n)) _
end More67
