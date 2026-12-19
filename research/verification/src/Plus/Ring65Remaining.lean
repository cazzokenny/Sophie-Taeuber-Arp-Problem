import Plus.Ring65Triangles
import Plus.WeaveGeneral
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

/-- What remains to be certified for the three indexed claims.
For each surviving layout and sign pattern, the search may assume
only the height bounds, not the other geometric inequalities. -/
def HeightTable (k : Nat) :=
  ∀t z,(t,z)∈residualList k → ∀i,0<i → i<k → ∀m n X Y : Int,
    0<n → 0<m → m<2*n →
    equations k t z (sideH k m n) X Y (rightH k t i m n X) (topH k m Y) →
      ∃w∈candidates,matchesRow w k t z (sideH k m n) X Y
        (rightH k t i m n X) (topH k m Y)

theorem tableSuffices (u : Narrow04.Index k) (c : HeightTable k) : HeightComplete k := by
  intro t z j i a b m n X Y v w r e
  have l : 0<(k:Int) := by omega
  have p : 0<sideH k m n :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) l) w) v
  have q : (t,z)∈residualList k :=
    List.mem_filter.mpr ⟨j,decide_eq_true (squareCases u p e)⟩
  exact c _ _ q _ a b _ _ _ _ v w r e

theorem necessary (u : Narrow04.Index k) (g : Dissection s k ps)
    (b : Division (hex s) qs) (j : Joins ps qs) (l : 2≤qs.length) (h : qs.length≤5) :
    qs.length=5 ∧ ∃t z,(t,z)∈residualList k ∧
      ∃a b c d,inCell t z s a b c d ∧ equations k t z s a b c d ∧
        ∀w∈candidates,¬matchesRow w k t z s a b c d := by
  obtain ⟨n,t,z,m,r⟩ := residual u g b j l h
  obtain ⟨a,b,c,d,x,e⟩ := readBranch r
  have p : (t,z)∈residualList k :=
    List.mem_filter.mpr ⟨m,decide_eq_true (squareCases u g.side e)⟩
  exact ⟨n,t,z,p,a,b,c,d,x,e,fun w j => rejected x w j⟩

theorem weightedConclusion (u : Narrow04.Index k) (g : Dissection s k ps)
    (h : HeightTable k) : NoSmall (hex s) ps ∧
      ∃n,Weave.Count s ps n ∧ 0<n ∧ 1+5*n≤k ∧
        (k=10 → n=1 ∧ ∀v w,active (hex s) (cuts (hex s) ps) v →
          active (hex s) (cuts (hex s) ps) w → Weave.Walk s ps v w) ∧
        (k=11 ∨ k=13 → n≤2) ∧ (k=17 → n≤3) :=
  finalReduction u g (tableSuffices u h)
#print axioms necessary
#print axioms weightedConclusion

end Ring65
