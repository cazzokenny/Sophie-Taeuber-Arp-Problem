import Plus.More67Short
import Plus.More67One
namespace More67
open Narrow Count15
set_option maxHeartbeats 1300000
variable {k n : Nat} {m i j x R : Int} {d : Row} {f : Bool}

def ClearStarts (k : Nat) :=
  firstEight k (k-3) ∧ firstEight k (k-2) ∧ firstEight k (k-1)

theorem afterSeven (size : 4≤k) (done : ClearStarts k)
    (p : m=(k:Int)-1 ∨ m=(k:Int)-2)
    (ri : 0<i) (rj : 0<j) (l : i+j<m-n)
    (y : Root (Yeq (24*(ratioAfter n m f k 1).1^2)
      (prime*(ratioAfter n m f k 1).2^2) i j)) :
    15≤n ∧ (f=false → 16≤n) := by
  let h := (m-skip f).toNat
  have g : skip f=0 ∨ skip f=1 := by cases f <;> decide
  have b : h=k-3 ∨ h=k-2 ∨ h=k-1 := by unfold h;omega
  have cl : firstEight k h := by
    rcases b with b|b|b
    · rw [b];exact done.1
    · rw [b];exact done.2.1
    rw [b];exact done.2.2
  obtain ⟨r,w,_,a,e⟩ := trace (k:=k) (t:=0) (h:=h) (f:=f) (m:=m) (n:=n)
    (by unfold h;omega) (by omega)
  have eq : ratioAfter n m f k 1=((num k h r:Int),(den h r:Int)) := by
    simpa only [num,den,fall,Nat.mul_one,Int.natCast_one] using e
  have need : 8≤r := by
    by_cases u : r<8
    · apply False.elim
      apply cl r w u i.toNat j.toNat (by omega) (by omega) (by omega)
      rw [Int.toNat_of_nonneg (by omega : 0≤i),Int.toNat_of_nonneg (by omega : 0≤j)]
      rw [eq] at y;exact y
    omega
  cases f <;> simp at a ⊢ <;> omega

theorem weightRestriction (h : d∈rows)
    (p : m=d.k-1 ∨ m=d.k-2)
    (ri : 0<i) (rj : 0<j) (l : i+j<m-n)
    (y : Root (Yeq (24*(ratioAfter n m f d.k 1).1^2)
      (prime*(ratioAfter n m f d.k 1).2^2) i j)) :
    2≤i ∨ 3≤j := by
  by_cases g : 2≤i ∨ 3≤j
  · exact g
  apply False.elim
  apply impossible h
  refine ⟨m,f,p,n,by omega,.inl ⟨j,rj,by omega,?_⟩⟩
  rw [show i=1 by omega] at y;exact y
end More67
