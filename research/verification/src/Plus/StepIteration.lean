import Plus.StepPrimitivePoint
open Poly Peel Gaps05 Density05
namespace Curve05
set_option maxHeartbeats 2000000
variable {A B a b c t : Int} {X Y : Rat}

theorem clearIdentity {a b c t x z u v : Rat}
    (h : x*t^2=a^2) (i : b^2=a^2+u*t^2) (j : c^2=a^2+v*t^2)
    (w : z*(4*a^2*b^2*c^2*t^2)=(a^4-u*v*t^4)^2) (p : 0<t)
    (d : 0<4*a^2*b^2*c^2*t^2) :
    twice u v x=z := by
  have q : 0<t^8 := by
    have s := Rat.mul_pos p p;have e := Rat.mul_pos s s;have := Rat.mul_pos e e;grind
  have n : (4*(x*(x+u)*(x+v)))*t^8=4*a^2*b^2*c^2*t^2 := by
    rw [show 4*(x*(x+u)*(x+v))*t^8=4*(x*t^2)*((x+u)*t^2)*((x+v)*t^2)*t^2 by grind,
      show (x+u)*t^2=b^2 by grind,show (x+v)*t^2=c^2 by grind,h]
  have r : 0<4*(x*(x+u)*(x+v)) := Peel.small q (by rw [Rat.zero_mul,n];exact d)
  apply canc r
  unfold twice
  rw [Rat.div_mul_cancel (by grind)]
  apply canc q
  rw [Rat.mul_assoc z,n,w,
    show (x^2-u*v)^2*t^8=((x*t^2)^2-u*v*t^4)^2 by grind,h];grind

theorem nextX (q : Grid A B a b c t) :
    twice A B (coord a t^2)=(coord (liftX A B a t) (denom a b c t))^2 := by
  have h := coordSq a t q.pos
  have u := congrArg (fun v : Int => (v:Rat)) q.eq1
  have v := congrArg (fun v : Int => (v:Rat)) q.eq2
  have w := coordSq (liftX A B a t) (denom a b c t) q.denomPos
  have d : (denom a b c t)^2=4*a^2*b^2*c^2*t^2 := by
    unfold denom
    rw [Int.mul_pow,Int.mul_pow,Int.mul_pow,Int.mul_pow,Int.natAbs_pow_two,Int.natAbs_pow_two,
      Int.natAbs_pow_two];grind
  have e := congrArg (fun v : Int => (v:Rat)) d
  have n := Rat.mul_pos (castPos q.denomPos) (castPos q.denomPos)
  simp only [Rat.intCast_pow,Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat] at h u v e
  have r : 0<4*(a:Rat)^2*b^2*c^2*t^2 := by rw [←e];grind
  rw [e] at w
  apply clearIdentity h u v _ (castPos q.pos) r
  rw [w,liftX]
  simp only [Rat.intCast_pow,Rat.intCast_sub,Rat.intCast_mul]

def iter (A B X : Rat) : Nat → Rat
  | 0 => X
  | n+1 => twice A B (iter A B X n)

theorem addition (u v r : Rat) (m n : Nat) :
    iter u v r (m+n)=iter u v (iter u v r m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [←Nat.add_assoc,iter,ih,iter]

theorem iterGrid (q : Grid A B a b c t) (n : Nat) :
    ∃ r s u v, Grid A B r s u v ∧ (2:Int)^n∣v ∧ iter A B (coord a t^2) n=coord r v^2 := by
  induction n with
  | zero => exact ⟨_,_,_,_,q,by simp,rfl⟩
  | succ n ih =>
    obtain ⟨x,y,z,d,g,⟨k,f⟩,l⟩ := ih
    exact ⟨_,_,_,_,g.next,⟨(x.natAbs:Int)*y.natAbs*z.natAbs*k,
      by unfold denom;rw [f,Int.pow_succ];grind⟩,by rw [iter,l,nextX g]⟩

theorem noReturn (q : Grid A B a b c t) {n : Nat} (h : 0<n)
    (e : iter A B (coord a t^2) n=coord a t^2) : False := by
  have loop (m : Nat) : iter A B (coord a t^2) (n*m)=coord a t^2 := by
    induction m with
    | zero => rw [Nat.mul_zero];rfl
    | succ m ih => rw [Nat.mul_succ,addition,ih,e]
  obtain ⟨x,_,_,v,g,d,k⟩ := iterGrid q (n*t.natAbs)
  rw [loop] at k
  have z := coordPos _ _ g.ox g.pos
  have l := coordPos _ _ q.ox q.pos
  have m := Nat.mul_le_mul_right t.natAbs h
  rw [Nat.one_mul] at m
  exact fresh (x:=a) q.pos g.pos g.ox m d (canc (show 0<coord a t+coord x v by grind) (by grind))
end Curve05
