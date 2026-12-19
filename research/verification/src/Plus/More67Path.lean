import Plus.More67Trace
namespace More67
open Narrow Count15 Strip Patch15
set_option maxHeartbeats 1200000
variable {n t h k : Nat} {m : Int} {f : Bool}

def skip (f : Bool) : Int := if f then 0 else 1

theorem trace (w : m=(h:Int)-2*t+skip f) (l : (n:Int)+2≤m) :
    ∃r : Nat,2*r≤h ∧ 2*t+n+(if f then 1 else 0)≤2*r+1 ∧ 2*r≤2*t+n+(if f then 1 else 0) ∧
      ratioAfter n m f (num k h t) (den h t)=((num k h r:Int),(den h r:Int)) := by
  induction n generalizing m t f with
  | zero =>
    have g : skip f≤1 := by cases f <;> decide
    exact ⟨t,by omega,by split <;> omega,by split <;> omega,rfl⟩
  | succ n ih =>
    cases f
    · have e : skip false=1 := rfl
      have y := ih (m:=m-1) (f:=true) (t:=t)
        (by rw [show skip true=0 by rfl];omega) (by omega)
      obtain ⟨r,p,a,b,c⟩ := y
      simp only [if_true] at a b
      exact ⟨r,p,by simp;omega,by simp;omega,c⟩
    · have e : skip true=0 := rfl
      obtain ⟨r,p,a,b,c⟩ := ih (m:=m-1) (f:=false) (t:=t+1)
        (by rw [show skip false=1 by rfl];omega) (by omega)
      simp only [Bool.false_eq_true,if_false] at a b
      refine ⟨r,p,by simp;omega,by simp;omega,?_⟩
      rw [ratioAfter,show (num k h t:Int)*(m-1)=(num k h (t+1):Int) by
        unfold num;rw [fall,←Nat.mul_assoc];simp only [Int.natCast_mul]
        rw [show (↑(h-1-2*t):Int)=m-1 by omega,Int.mul_assoc],
        show (den h t:Int)*m=(den h (t+1):Int) by
          unfold den;rw [fall,Int.natCast_mul,show (↑(h-2*t):Int)=m by omega]]
      exact c

theorem initialTrace (kp : 4≤k) (start : m=(k:Int)-1 ∨ m=(k:Int)-2)
    (l : (n:Int)+2≤m) (f : Bool) :
    ∃h r : Nat,(h=k-3 ∨ h=k-2 ∨ h=k-1) ∧ 2*r≤h ∧ n≤2*r+1 ∧ 2*r≤n+1 ∧
      ratioAfter n m f k 1=((num k h r:Int),(den h r:Int)) := by
  let h := (m-skip f).toNat
  have g : skip f=0 ∨ skip f=1 := by cases f <;> decide
  obtain ⟨r,p,u,v,d⟩ := trace (t:=0) (h:=h) (f:=f) (k:=k) (by unfold h;omega) l
  exact ⟨h,r,by unfold h;omega,p,by split at u <;> omega,by split at v <;> omega,by simpa only [num,den,fall,Nat.mul_one,Int.natCast_one] using d⟩

theorem ofComplete (kp : 4≤k) (done : Complete k) : ¬Possible prime k := by
  rintro ⟨m,f,cond,n,l,hit⟩
  obtain ⟨h,r,e,w,_,_,d⟩ := initialTrace kp cond l f
  rw [d] at hit
  rcases e with rfl|rfl|rfl
  · exact done.1 r w hit
  · exact done.2.1 r w hit
  exact done.2.2 r w hit
end More67
