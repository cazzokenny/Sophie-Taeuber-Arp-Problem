import Plus.MissingPower
import Plus.MissingDigit
open Poly
namespace Shapes10
set_option maxHeartbeats 1200000

def Entry (p : Nat) (A x : Int) (j u v : Nat) :=
  (j=0 ∧ u+v=0) ∨ (0<j ∧ 0<u+v ∧ Digit p A x j (u+v) (decide (0<u)))

structure Pair (A x : Int) (m a b : Nat) : Prop where
  input : 0<m
  left : 0<a
  right : 0<b
  small : a*b≤m
  atPrime : ∀ p, IsPrime p → ∃ j u v,
    AtPower p m j ∧ AtPower p a u ∧ AtPower p b v ∧ Entry p A x j u v

variable {A x y : Int} {a b m n p j k u v : Nat}

theorem splitDigit (hp : IsPrime p) (d : Root p A j x) (l : 0<j) :
    ∃ u v, u+v≤j ∧ Entry p A x j u v := by
  obtain ⟨e,s,g,w,h⟩ := digitExists hp d l
  cases s with
  | false => exact ⟨0,e,by omega,.inr ⟨l,by omega,by simpa using h⟩⟩
  | true => exact ⟨e,0,by omega,.inr ⟨l,by omega,by simpa [g] using h⟩⟩

theorem encode (hm : 0<m) (d : (m:Int) ∣ A+x^2) :
    ∃ a b, Pair A x m a b := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases r : m=1
    · subst m
      refine ⟨1,1,hm,by decide,by decide,by decide,?_⟩
      intro p hp
      have z := atZero (Junction.nondiv (by decide) hp.1)
      exact ⟨0,0,0,z,z,z,.inl ⟨rfl,rfl⟩⟩
    obtain ⟨p,hp,g⟩ := Thin.factor m (by omega)
    obtain ⟨j,t,l,pt,lt,r,h⟩ := peelPower hp hm g
    have step : (p:Int)^j*t ∣ A+x^2 := by
      rwa [r,Int.natCast_mul,Int.natCast_pow] at d
    obtain ⟨a,b,w⟩ := ih t lt pt (Int.dvd_trans (Int.dvd_mul_left _ _) step)
    obtain ⟨u,v,hi,z⟩ := splitDigit (A:=A) (x:=x) (j:=j) hp
      (Int.dvd_trans (Int.dvd_mul_right _ _) step) l
    have := hp.1
    have f : 0<p := by omega
    refine ⟨p^u*a,p^v*b,hm,Nat.mul_pos (Nat.pow_pos f) w.left,
      Nat.mul_pos (Nat.pow_pos f) w.right,?_,?_⟩
    · rw [r,show p^u*a*(p^v*b)=p^(u+v)*(a*b) by rw [Nat.pow_add];grind]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right f hi) w.small
    intro q hq
    obtain ⟨i,c,e,m1,m2,m3,s⟩ := w.atPrime q hq
    by_cases t1 : q=p
    · subst q
      have eq := m1.unique hp (atZero h)
      have n0 : c+e=0 := by
        rcases s with ⟨_,s⟩|⟨l0,_⟩ <;> omega
      have g1 : c=0 := by omega
      have g2 : e=0 := by omega
      subst c;subst e
      exact ⟨j,u,v,⟨_,r,h⟩,by simpa using m2.lift u,by simpa using m3.lift v,z⟩
    exact ⟨i,c,e,by rw [r];exact m1.adjoin hp hq t1 j,m2.adjoin hp hq t1 u,
      m3.adjoin hp hq t1 v,s⟩

theorem Pair.compare (h : Pair A x m a b) (g : Pair A y n a b) (hp : IsPrime p) :
    ∃ j e, AtPower p m j ∧ AtPower p n j ∧ AtPower p (a*b) e ∧ (p:Int)^e∣2*(x-y) := by
  obtain ⟨j,r,s,f,d,l,z⟩ := h.atPrime p hp
  obtain ⟨k,t,u,f',d',l',z'⟩ := g.atPrime p hp
  have := d.unique hp d'
  have := l.unique hp l'
  subst t;subst u
  refine ⟨j,r+s,f,?_,d.mul hp l,?_⟩
  · suffices j=k from this.symm ▸ f'
    rcases z with ⟨_,_⟩|⟨_,_,c⟩ <;> rcases z' with ⟨_,_⟩|⟨_,_,c'⟩
    all_goals first | omega | exact (digitRead hp c c').1
  rcases z with ⟨_,w⟩|⟨_,_,c⟩
  · rw [w];simp
  rcases z' with ⟨_,_⟩|⟨_,_,c'⟩
  · omega
  exact (digitRead hp c c').2

theorem Pair.div (h : Pair A x m a b) (g : Pair A y n a b) : m∣n := by
  apply allPowers h.input
  intro p hp i v
  obtain ⟨j,_,w,d,_⟩ := h.compare g hp
  rw [v.unique hp w];exact d.divides

theorem Pair.decode (h : Pair A x m a b) (g : Pair A y n a b) :
    m=n ∧ a*b ∣ (2*(x-y)).natAbs := by
  refine ⟨Nat.dvd_antisymm (h.div g) (g.div h),allPowers (Nat.mul_pos h.left h.right) ?_⟩
  intro p hp i v
  obtain ⟨_,e,_,_,w,d⟩ := h.compare g hp
  rw [v.unique hp w]
  simpa only [Int.natAbs_pow,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr d
end Shapes10
