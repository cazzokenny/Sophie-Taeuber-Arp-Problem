import Plus.More67Initial
import Plus.More67Delay
namespace More67
open Count15 Narrow
set_option maxHeartbeats 1200000
variable {n : Nat} {m i j x R : Int} {d : Row} {f : Bool}

/-- A rational relative coordinate in (0,1), with no restriction on the
weights beyond positivity of the three children. -/
theorem rationalDelay (h : d∈rows) (p : m=d.k-1 ∨ m=d.k-2)
    (ri : 0<i) (rj : 0<j) (l : i+j<m-n)
    (y : Root (Yeq (24*(ratioAfter n m f d.k 1).1^2)
      (prime*(ratioAfter n m f d.k 1).2^2) i j)) :
    15≤n ∧ (f=false → 16≤n) ∧ (2≤i ∨ 3≤j) := by
  have w := weightRestriction h p ri rj l y
  obtain ⟨k,e,g,s⟩ := clearance h
  rw [e] at p y
  obtain ⟨a,b⟩ := afterSeven g s p ri rj l y
  exact ⟨a,b,w⟩

theorem delay15 (h : d∈rows) (l : 0<R) (p : m=d.k-1 ∨ m=d.k-2)
    (u : Steps n m f (48*d.k*R) x)
    (e : JunctionAt (48*R^2*prime) x (m-n)) :
    15≤n ∧ (f=false → 16≤n) := by
  obtain ⟨i,j,a,b,t,g⟩ := firstApex h l u e
  obtain ⟨r,s,_⟩ := rationalDelay h p a b t g
  exact ⟨r,s⟩

theorem noEarlyJunction (h : d∈rows) (l : 0<R) (p : m=d.k-1 ∨ m=d.k-2)
    (u : Steps n m f (48*d.k*R) x) (s : n≤14 ∨ n=15 ∧ f=false) :
    ¬JunctionAt (48*R^2*prime) x (m-n) := by
  intro e
  obtain ⟨a,b⟩ := delay15 h l p u e
  rcases s with g|⟨g,v⟩
  · omega
  have := b v;omega
end More67
