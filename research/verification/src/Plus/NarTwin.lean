import Plus.NarParallel
open Poly
namespace Narrow
set_option maxHeartbeats 2100000
variable {p : Nat} {k R W L w x y m r t n : Int} {ts us : List Cell}

namespace Small
theorem endPiece {m r : Int} {ts : List Cell} (s : Small p k R W L)
    (u : 0<w) (d : w≤W) (a : GoodWidth p k R W L w)
    (g : 0<m) (f : m<k) (h : r≤R*p) (e : w*(2*r-w)=2*m*(L*p))
    (z : Tree (L*p) (.trap w r) m ts) :
    ∃ v, Cell.trap w v ∈ ts ∧ w*(2*v-w)=2*(L*p) := by
  cases z with
  | leaf _ _ E => exact ⟨_,List.mem_cons_self,E⟩
  | base b => exact False.elim (s.noBase u (by omega) g h e b)
  | triangle l b q => exact False.elim (s.toFrame.noTriangle l (by omega) q)
  | turn b => exact False.elim (b.elim (s.noY a (by omega)) (s.toFrame.noSloping d))
  | leg l b c _ q _ t =>
    obtain ⟨v,y,j⟩ := endPiece s u d a b (by omega) (by omega) q t
    exact ⟨v,List.mem_append_right _ y,j⟩
termination_by m.toNat
decreasing_by omega

end Small

theorem Small.both (s : Small p k R W L)
    (u : 0<w) (d : w≤W) (a : GoodWidth p k R W L w)
    (b : 0<m) (c : 0<n) (f : m+n<k)
    (h : r≤R*p) (H : t≤R*p) (e : w*(2*r-w)=2*m*(L*p)) (E : w*(2*t-w)=2*n*(L*p))
    (z : Tree (L*p) (.trap w r) m ts) (Z : Tree (L*p) (.trap w t) n us) : ¬(ts++us).Nodup := by
  obtain ⟨v,j,r1⟩ := s.endPiece u d a b (by omega) h e z
  obtain ⟨y,l,t1⟩ := s.endPiece u d a c (by omega) H E Z
  have q : 2*v-w=2*y-w := Int.eq_of_mul_eq_mul_left (show w≠0 by omega) (by grind)
  rw [show y=v by omega] at l
  exact twins j l

theorem eqDim {z : Int} (l : 0<x) (e : x*y=x*z) : y=z :=
  Int.eq_of_mul_eq_mul_left (by omega) e
end Narrow
