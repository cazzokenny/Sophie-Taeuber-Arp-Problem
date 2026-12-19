import Plus.NarTwin
open Poly
namespace Narrow
set_option maxHeartbeats 2500000
variable {p : Nat} {k R W L x y m : Int} {ts : List Cell}

namespace Small
/-- A non-repeating box below the scale threshold must already be a unit. -/
theorem box {m x y : Int} {ts : List Cell} (s : Small p k R W L) (d : BoxData p k R W L x y m)
    (z : Tree (L*p) (.box x y) m ts) (u : ts.Nodup) : m=1 ∧ ts=[.box x y] := by
  have q := d.axes s
  obtain ⟨a,b,c,e,f,g,h,v⟩ := d
  have T := s.toFrame.light
  have l := s.one a (by omega) h v
  cases z with
  | rect => exact ⟨rfl,rfl⟩
  | triangle l b q => exact False.elim (s.toFrame.noTriangle l (by omega) q)
  | headY t => exact False.elim (t.elim (s.noY q.1 (by omega)) (s.noY q.2 (by omega)))
  | col i j x1 z1 t w p1 p2 =>
    obtain ⟨r1,r2⟩ := box s ⟨i,by omega,x1,e,by omega,g,t,v⟩ p1 (appendLeft u)
    obtain ⟨s1,s2⟩ := box s ⟨j,by omega,z1,e,by omega,g,w,v⟩ p2 (appendRight u)
    rw [r1] at t;rw [s1] at w
    rw [Int.mul_comm] at t w
    have h1 := eqDim e (t.trans w.symm)
    rw [r2,s2,h1] at u
    simp at u
  | row i j y1 z1 t w p1 p2 =>
    obtain ⟨r1,r2⟩ := box s ⟨i,by omega,c,y1,f,by omega,t,s.other t l⟩ p1 (appendLeft u)
    obtain ⟨s1,s2⟩ := box s ⟨j,by omega,c,z1,f,by omega,w,s.other w l⟩ p2 (appendRight u)
    rw [r1] at t;rw [s1] at w
    have h1 := eqDim c (t.trans w.symm)
    rw [r2,s2,h1] at u
    simp at u
  | @diag _ _ w r t _ _ _ _ i j y1 z1 _ r1 t1 p1 p2 m1 m2 =>
    have w1 : GoodWidth p k R W L w := by rcases y1 with y1|y1;rw [y1];exact q.1;rw [y1];exact q.2
    exact False.elim ((s.both (by omega) (by omega) w1 i j b (by omega) (by omega) p1 p2 m1 m2) u)
termination_by m.toNat
decreasing_by all_goals omega
end Small
end Narrow
