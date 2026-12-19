import Plus.TwoPower
open Poly Poly.Lengths Peel
namespace Exact
set_option maxHeartbeats 1400000
def side (j k : Nat) (x : Rat) : Prop := if j%2=0 then Hot k x else Cold k x
theorem conflict {i j k l : Nat} {x y : Rat} (a : side i k x) (b : side j l y)
    (p : i%2≠j%2) (u : 1≤k+l) : x≠y := by
  unfold side at *
  split at a <;> split at b
  · omega
  · exact versus a b u
  · exact Ne.symm (versus b a (by omega))
  · omega

theorem side.shrink {j k l : Nat} {x : Rat} (h : side j k x) (a : l≤k) : side j l x := by
  unfold side at *;split <;> split at h
  · exact h.shrink a
  · omega
  · omega
  · exact h.shrink a

theorem side.jump {j k : Nat} {x y : Rat} (h : side (j+2) k x) (p : 0<y)
    (e : y*(j+1:Nat)=x*j) : side j (k+1) y := by
  unfold side at *
  split <;> split at h
  · exact h.grow j (j+1) (by omega) (by omega) e
  · omega
  · omega
  · exact h.grow (j+1) j (by omega) (by omega) p e

theorem oddFrac {x : Rat} (a b : Nat) (u : a%2=1) (v : b%2=1)
    (h : x*b=a) : Odd x := ⟨a,b,by omega,by omega,by simpa using h⟩
theorem evenOver {x : Rat} (a b : Nat) (u : a%2=0) (v : b%2=1)
    (h : x*b=a) : Hot 1 x :=
  evenFrac (a:=(a:Int)) (b:=(b:Int)) (by omega) (by omega) (by simpa using h)
theorem evenUnder {x : Rat} (a b : Nat) (u : a%2=1) (v : b%2=0) (p : 0<x)
    (h : x*b=a) : Cold 1 x := by
  have e := Rat.mul_inv_cancel x (by grind)
  refine ⟨x⁻¹,evenOver b a v u ?_,e⟩
  rw [←h,← Rat.mul_assoc,Rat.mul_comm x⁻¹,e];grind
namespace Data
variable {N m r : Nat} (d : Data N m r)
theorem vStep {j : Nat} (a : 1≤j) (b : j+2≤m+1) :
    d.v j*((j:Rat)+1)=d.v (j+2)*j := by
  unfold v;rw [Rat.mul_assoc,d.uLaw.straight d.M a b,Rat.mul_assoc]
theorem initialParity (odd : N%2=1) {j : Nat} (lo : 1≤j) (hi : j≤m) (endp : m≤j+1) :
    side j 0 (d.u j) ∧ side j 0 (d.v j) ∧
    (m%2=1 → j%2=0 → Hot 1 (d.u j) ∧ Hot 1 (d.v j)) := by
  have k : d.v j*N=↑(3*j:Nat) ∧ d.u j*m=j := by
    have u : d.u j*m=j := by
      by_cases e : j=m
      · rw [e,d.uStart];grind
      have t := d.uLaw.product j lo (by omega)
      rw [show j+1=m by omega,d.uStart] at t
      rw [show d.u j=j*d.D by grind,Rat.mul_assoc,d.mD];grind
    have v : d.v j*N=↑(3*j:Nat) := by
      unfold v
      rw [d.weight,show m*d.A*d.u j*N=d.u j*m*(d.A*N) by grind,u,d.area,Rat.natCast_mul]
      simp;grind
    exact ⟨v,u⟩
  by_cases z : j%2=0
  · simp only [side,if_pos z]
    have v := evenOver (3*j) N (by omega) odd k.1
    by_cases w : m%2=1
    · have u := evenOver j m z w k.2
      exact ⟨u.shrink (by omega),v.shrink (by omega),fun _ _ => ⟨u,v⟩⟩
    have eq : d.u j=1 := by rw [show j=m by omega,d.uStart]
    rw [eq]
    exact ⟨(fromOdd oddOne).1,v.shrink (by omega),by omega⟩
  · simp only [side,if_neg z]
    have v := (fromOdd (oddFrac (3*j) N (by omega) odd k.1)).2
    by_cases w : m%2=1
    · exact ⟨(fromOdd (oddFrac j m (by omega) w k.2)).2,v,by omega⟩
    have u := evenUnder j m (by omega) (by omega) (d.up lo (by omega)) k.2
    exact ⟨u.shrink (by omega),v,by omega⟩

theorem indexParity (odd : N%2=1) {j : Nat} (lo : 1≤j) (hi : j≤m) :
    side j ((m-j)/2) (d.u j) ∧ side j ((m-j)/2) (d.v j) := by
  induction e : (m-j)/2 generalizing j with
  | zero =>
    have t := d.initialParity odd lo hi (by omega)
    exact ⟨t.1,t.2.1⟩
  | succ k ih =>
    have t := ih (j:=j+2) (by omega) (by omega) (by omega)
    have u := d.uLaw.straight d.M lo (by omega)
    have v := d.vStep lo (by omega)
    rw [←cast1] at u v
    exact ⟨t.1.jump (d.up lo (by omega)) u,t.2.jump (d.vp lo (by omega)) v⟩
#print axioms indexParity
end Data
end Exact
