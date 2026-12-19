import Plus.StepVizContent
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

open Poly.Frame
variable {K : Type} [Field K]

theorem active (i : Face) (k : i≠0) : i.val∈ints := by
  have n : i.val≠0 := fun e => k (Fin.ext e)
  exact List.mem_map.mpr ⟨i.val-1,List.mem_range.mpr (by omega),by omega⟩

theorem index (h : Nat) (w : h∈ints) : 0<h ∧ h<25 := by
  obtain ⟨i,u,rfl⟩ := List.mem_map.mp w
  have := List.mem_range.mp u
  omega

namespace Grouping
variable (G : Grouping)
def target (i j : Face) : Nat := if G.swap i=G.swap j then j.val else 25

theorem targetMem (i j : Face) (v : j≠0) : G.target i j∈both := by
  unfold target;split
  · exact List.mem_append.mpr (.inl (active j v))
  exact List.mem_append.mpr (.inr (by simp))

theorem clash {h i j : Face} (u : G.avg (primary K h)=primary K h)
    (m : G.r i=G.r j) : (entry i.val h.val:K)=(entry (G.target i j) h.val:K) := by
  have e := G.agree u i j m (G.swap i)
  dsimp only [aligns,primary,col] at e
  unfold target
  cases a : G.swap i <;> cases b : G.swap j <;> simp [a,b] at e ⊢
  · exact e
  · rw [e];change 0=((0:Int):K);grind
  · rw [e];change 0=((0:Int):K);grind
  exact e

theorem spread (w : Large K) (n : G.count<24) (t : ¬RankAtLeast (G.tests K) (Frame09.D K) (25-G.count))
    (h : Face) (e : h.val∈ints) (v : (f[h.val]!:K)≠0) : G.Single h := by
  intro j m
  have k := index _ e
  have r : j≠0 := by
    intro b
    rw [b,G.oneOuter] at m
    have z := (G.outer _).mp m.symm;rw [z] at k;exact (by decide : ¬0<(0:Face).val) k.1
  have l := G.clash (G.forced w n t 0 G.singleOuter) m.symm
  have g := singletonTest e (G.targetMem _ _ r) v l
  unfold target at g;split at g
  · exact Fin.ext g
  omega

theorem noMerge (w : Large K) (n : G.count<24) (t : ¬RankAtLeast (G.tests K) (Frame09.D K) (25-G.count))
    (i j : Face) (l : i.val<j.val) (a : G.r i=G.r j) : False := by
  have v : j≠0 := by intro q;rw [q] at l;exact Nat.not_lt_zero _ l
  have b : i≠0 := by intro e;rw [e,G.oneOuter] at a;exact v ((G.outer _).mp a.symm)
  have z : i.val<G.target i j := by unfold target;split <;> omega
  have e := G.clash (G.forced w n t 0 G.singleOuter) a
  apply obstruction w (active i b) (G.targetMem _ _ v) z e
  intro h r g
  let u : Face := ⟨h,(index _ r).2⟩
  exact G.clash (G.forced w n t u (G.spread w n t u r g)) a

theorem bound (w : Large K) (n : G.count<24) : RankAtLeast (G.tests K) (Frame09.D K) (25-G.count) := by
  apply Classical.byContradiction;intro t
  have r : G.refs=faces := by
    apply List.filter_eq_self.mpr
    intro a _
    have b := G.repeatRef a
    by_cases l : a.val<(G.r a).val
    · exact False.elim (G.noMerge w n t a _ l b.symm)
    by_cases k : (G.r a).val<a.val
    · exact False.elim (G.noMerge w n t _ a k b)
    exact decide_eq_true (Fin.ext (by omega))
  have h := G.size
  rw [r,show faces.length=25 by decide] at h;omega

theorem rational (n : G.count<24) : RankAtLeast (G.tests Rat) (Frame09.D Rat) (25-G.count) :=
  G.bound (bigChar Rat 0 (.inl rfl)) n

theorem modular (K : Type) [Field K] (q : Nat) [IsCharP K q] (l : 24<q)
    (n : G.count<24) : RankAtLeast (G.tests K) (Frame09.D K) (25-G.count) :=
  G.bound (bigChar K q (.inr l)) n

#print axioms rational
#print axioms modular
end Grouping
end Frame09
