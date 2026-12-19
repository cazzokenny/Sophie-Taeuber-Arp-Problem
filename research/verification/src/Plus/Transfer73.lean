import Plus.TwoPairs
open Poly Poly.Lengths Peel
namespace Exact
/-! The implication of Study 07 is a logical consequence of the stronger
unconditional result once the explicit 24-rectangle witness has been checked.
This proof does not depend on a threshold computed from the input tiling. -/
def Template (n : Nat) :=
  ∃ (D : Int) (rs : List Rect), 0<D ∧ 2≤n ∧ rs.length=n ∧
    (∀ r∈rs, 0<r.u ∧ 0<r.v ∧ n*r.u*r.v=D*D) ∧
    Covers (tile D D 0) (rs.map (place 1 1)) ∧ (rs.map Rect.u).Nodup
theorem exists24 : Template 24 := by
  refine ⟨dimD,board false,by decide,by decide,by decide +kernel,?_,?_,by decide +kernel⟩
  · intro r h;exact (boardOK false).1 r h
  exact balanced_covers (by decide +kernel) (boardOK false).2.1 (boardOK false).2.2
theorem transfer (_witness : ∃ n, Template n) :
    ∃ B : Nat, ∀ N, B≤N → Nat.gcd N 6=1 → Attainable N := ⟨73,hexagon73⟩

theorem alternating (p : Nat) (hp : IsPrime p) (lo : 11≤p) : ∃ s ps, TwoPairs s p ps := by
  let d := Data.init (N:=p) (m:=p/3) (r:=p%3) (by omega)
    (by have := hp.2 3 (by omega) (by omega);omega) lo
  exact d.pairs (by have := hp.2 2 (by omega) (by omega);omega)
#print axioms transfer
#print axioms exists24
#print axioms alternating
end Exact
