import Plus.NarTerminal
open Poly
namespace Narrow
set_option maxHeartbeats 1800000
variable {p : Nat} {k R W L : Int}
namespace Small

theorem path {m r : Int} {ts : List Cell}
    (s : Small p k R W L) (t : 0<m) (h : m≤k) (e : W*(2*r-W)=2*m*(L*p))
    (z : Tree (L*p) (.trap W r) m ts) (u : ts.Nodup) :
    m=1 ∨ (m=2 ∧ ∃d, W*d=L*p ∧ Cell.box W d∈ts) := by
  have F := s.toFrame
  cases z with
  | leaf => exact .inl rfl
  | triangle l b q => exact False.elim (F.noTriangle l (by omega) q)
  | turn b => exact False.elim (b.elim (F.noY h) (F.noSloping (Int.le_refl _)))
  | base b => exact False.elim (F.noBase t h (F.fits t e) e b)
  | leg l b c v q p1 p2 =>
    obtain ⟨a,d⟩ := s.box (s.detached l (by omega) c v) p1 (appendLeft u)
    rw [a,Int.one_mul] at v
    rcases path s b (by omega) q p2 (appendRight u) with y|⟨_,z,r,g⟩
    · exact .inr ⟨by omega,_,v,List.mem_append_left _ (by rw [d];exact List.mem_cons_self)⟩
    rw [eqDim F.light.2.1 (r.trans v.symm)] at g
    exact False.elim (twins (by rw [d];exact List.mem_cons_self) g u)
termination_by m.toNat
decreasing_by omega

theorem repeatPair {ts : List Cell} (s : Small p k R W L)
    (f : Tree (L*p) (.trap W ((p+24*k)*R)) k ts) : ¬ts.Nodup := by
  have a := s.kpos
  intro g
  have := s.path (by omega) (by omega) s.toFrame.initialArea f g
  omega
end Small

/-- An unrestricted frame still forces divisibility. The strict lower bound
    uses the pair argument and oddness of the prime. -/
theorem frameBound {ts : List Cell} (s : Frame p k R W L)
    (f : Tree (L*p) (.trap W ((p+24*k)*R)) k ts) :
    k∣R ∧ (ts.Nodup → (p:Int)<2*k*R) := by
  have a := s.kpos
  refine ⟨s.exactScale (by omega) (by omega) s.initialArea f,?_⟩
  intro g
  by_cases h : 2*k*R<p
  · exact False.elim (Small.repeatPair ⟨s,h⟩ f g)
  have t := (prime23 s.hp s.large).1
  rw [show 2*k*R=2*(k*R) by grind] at h ⊢
  omega
end Narrow
