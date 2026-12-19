import Plus.StepVizForcing
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

open Poly Exact Sel05

def CommonOrder (p : Nat) (v : Board Rat) :=
  (∀ i,LocalUnit p (v (i,false)) ∧ LocalUnit p ((p:Rat)*v (i,true))) ∨
  (∀ i,LocalUnit p ((p:Rat)*v (i,false)) ∧ LocalUnit p (v (i,true)))

def RealReceiver (v : Board Rat) :=
  RankTwo (whole Arch.Real activeAll) ∧
  (∀ m : Mark,m 0=false → Several m → Proper m → ¬RankTwo (whole Arch.Real m)) ∧
  ∀ a : Face → Arch.Real,a 0=0 → total faces a=0 →
    ∃ u : Support → Arch.Real,zeros u ∧ ∀ i,rate v u i=a i

theorem realReceiver {v : Board Rat} (p : Interior v) (g : Killed (D Rat) v) : RealReceiver v :=
  ⟨(keepRank _ _).mpr fullRank,fun _ e a b t => minimalRank e a b ((keepRank _ _).mp t),
    force _ p g⟩

structure FrameResult {p m r : Nat} (d : Data p m r) (x y : Rat) : Prop where
  inserted : Contains d x y
  list : inner.map (fun i => template x y (i,false))=entries x false
  outer : template x y (0,false)=x ∧ template x y (0,true)= -y
  pos : Interior (template x y)
  mass : ∀ i : Face,i≠0 → template x y (i,false)*template x y (i,true)=d.A
  seam : Killed (D Rat) (template x y)
  synchronized : CommonOrder p (template x y)
  receives : Receives (template x y) activeAll
  exclusive : ∀ m,Receives (template x y) m → m=activeAll
  realSupport : RealReceiver (template x y)
  reach : ∀ a : Face → Rat,Load a →
    ∃ u,Allowed (m-24) still u ∧ Fixed (spans u) ∧ ∀ i,variation (template x y) i (spans u)=a i
  extend : ∀ a s,∃ e v,Allowed (m-24) e v ∧ ∀ i,response a (spans v) i=boundary a i s

theorem assemble {p m r : Nat} (hp : IsPrime p) (l : 73≤p) (a : 24≤m) (d : Data p m r) :
    FrameResult d (d.X true 24) (d.X true 25) := by
  have t := insertU d a hp
  have g := d.xLaw true
  have k := positive (g.pos 24 (by decide) (by omega)) (g.pos 25 (by decide) (by omega))
  have v := genuine (d.X true 24) (d.X true 25)
  have u := minimal k v
  exact ⟨t,actualNames _ _,outside _ _,k,equalArea t.1,v,
    allSpans hp l (synchronized d hp a),u.1,u.2,realReceiver k v,
    receiverInArm _ k v,fullResponse _⟩

/-- Study 09 in the named support resolution of arm U. The field used in
    the rank test is independent of the prime indexing the construction. -/
theorem study09 {p : Nat} (hp : IsPrime p) (l : 73≤p) :
    Attainable p ∧
    (∃ m r,∃ d : Data p m r,24≤m ∧ FrameResult d (d.X true 24) (d.X true 25)) ∧
    (∀ a b,timesZ faces (X a) (Y b)=0) ∧
    ∀ G : Grouping,G.count<24 →
      RankAtLeast (G.tests Rat) (D Rat) (25-G.count) ∧
      ∀ (K : Type) [Field K] (q : Nat) [IsCharP K q],24<q →
        RankAtLeast (G.tests K) (D K) (25-G.count) := by
  have a := hp.2 2 (by decide) (by omega)
  have b := hp.2 3 (by decide) (by omega)
  obtain ⟨m,k,t⟩ := Lengths.splitCount p l (by omega) b
  let d := Data.init (N:=p) (m:=m) (r:=1+m%2) (by omega) (by omega) (by omega)
  exact ⟨prime73andAbove p l hp,⟨m,_,d,k,assemble hp l k d⟩,Cert.cross,
    fun G h => ⟨G.rational h,fun K _ q _ u => G.modular K q u h⟩⟩

#print axioms study09
end Frame09
