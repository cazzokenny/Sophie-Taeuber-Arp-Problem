import Plus.CrownPrefix
namespace Count15
open Narrow Patch15 Strip
set_option maxHeartbeats 2700000
set_option linter.unusedSectionVars false
variable {p : Nat} {k R W L x y w m A r i j z a b s t : Int} {ps qs ts : List Key}
variable {f : Bool} {n : Nat} {d : Row}

theorem firstApex (h : d∈rows) (l : 0<R)
    (u : Steps n m f (48*d.k*R) x)
    (e : JunctionAt (48*R^2*prime) x (m-n)) :
    ∃i j : Int, 0<i ∧ 0<j ∧ i+j<m-n ∧
      Root (Yeq (24*(ratioAfter n m f d.k 1).1^2)
        (prime*(ratioAfter n m f d.k 1).2^2) i j) := by
  have v := datum h l
  have k := v.kpos
  have pos := update (R:=R) (a:=d.k) (b:=1) ⟨by omega,by decide,by grind⟩ u
  obtain ⟨s,t,i,j,a,b,_,i1,j1,z,r,q⟩ := e
  exact ⟨i,j,i1,j1,z,s,x,a,b,fromY r q (normalize v pos)⟩

theorem delay (h : d∈rows) (c : m=d.k-1 ∨ m=d.k-2)
    (g : ∃i j : Int, 0<i ∧ 0<j ∧ i+j<m-n ∧
      Root (Yeq (24*(ratioAfter n m f d.k 1).1^2)
        (prime*(ratioAfter n m f d.k 1).2^2) i j)) :
    3≤n ∧ (f=false → 4≤n) := by
  obtain ⟨i,j,l,r,u,b⟩ := g
  obtain ⟨w,v,z⟩ := bounds h
  have k := (checkedRow h).1
  have q := factors (u:=f) (n:=n) (m:=m) (a:=d.k) (b:=1) prime_ok (by omega)
    (by omega) ⟨by dsimp;omega,by dsimp;decide,interval (by dsimp;omega) v,
      interval (by dsimp;decide) (by dsimp;omega)⟩
  obtain ⟨_,_,_,_,_,_,_,T⟩ := early prime_ok w q r (by omega) b
  have bad (a : n≤2 ∨ n=3 ∧ f=false) : False := by
    have b := smallProduct c k a
    have f1 := Int.mul_le_mul_of_nonneg_left b (Int.le_of_lt q.1)
    have f2 := Int.mul_le_mul_of_nonneg_right b (show 0≤d.k^2 from Int.le_of_lt (Int.pow_pos (by omega)))
    grind
  have y : 3≤n := by by_cases h : n≤2;exact False.elim (bad (.inl h));omega
  exact ⟨y,fun x => by by_cases h : n=3;exact False.elim (bad (.inr ⟨h,x⟩));omega⟩

/-- Study 16, a scale-independent part of the prefix restriction.
    No restriction on the sizes or structures of the later subtrees. -/
theorem firstY (h : d∈rows) (l : 0<R) (c : m=d.k-1 ∨ m=d.k-2)
    (u : Steps n m f (48*d.k*R) x)
    (e : JunctionAt (48*R^2*prime) x (m-n)) :
    3≤n ∧ (f=false → 4≤n) := delay h c (firstApex h l u e)
end Count15
