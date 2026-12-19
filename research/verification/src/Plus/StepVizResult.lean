import Plus.StepVizEmbedded
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

open Poly Exact

theorem Marked.Motion.congruent {F : Box → Box} (h : Marked.Motion F) (p : Box) :
    Cong p (F p) := by
  induction h generalizing p with
  | shift x y => exact Cong.move p x y
  | flip => exact Cong.mirror p
  | rot => exact Cong.turn p
  | id => exact Cong.refl p
  | comp a b i j => exact Cong.trans (j p) (i _)

theorem verified {p : Nat} (h : IsPrime p) (l : 73≤p) :
    (∃ m r,∃ d : Data p m r,24≤m ∧ FrameResult d (d.X true 24) (d.X true 25) ∧
      ∃ s ps,Dissection s p ps ∧ Marked.Embedded (d.X true 24,d.X true 25) s ps) ∧
    (∀ a b,timesZ faces (X a) (Y b)=0) ∧
    ∀ G : Grouping,G.count<24 →
      RankAtLeast (G.tests Rat) (D Rat) (25-G.count) ∧
      ∀ (K : Type) [Field K] (q : Nat) [IsCharP K q],24<q →
        RankAtLeast (G.tests K) (D K) (25-G.count) :=
  ⟨Marked.connected h l,(study09 h l).2.2⟩

#print axioms verified
end Frame09
