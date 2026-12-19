import Plus.MissingCount
import Plus.BandSide
open Lean.Grind
namespace Shapes10
set_option maxHeartbeats 1400000
theorem Gpos (n : Nat) : 0<G n := by unfold G span;omega
theorem Gmono (i j : Nat) (g : i≤j) : G i≤G j := by
  by_cases h : i=0
  · subst i;unfold G span;simp
  exact Nat.succ_le_succ (logOrder (by omega : 0<2*i) (by omega))

variable {R : Type} [CommSemiring R] [IsCharP R 0]
variable {xs ys : List (Rim R)} {A N p Δ C L : Nat}

def Neighbourhood (C N : Nat) (xs ys : List (Rim R)) :=
  ys.length≤C*(G N)^10*(1+F xs+K xs)

/-- Study 10, corollary, first inequality. The neighbourhood
    estimate is exactly the extra input from the paper. -/
theorem totalBound (scale : Scale A N) (ok : ∀ r∈xs,Tile A r)
    (sub : ys.Sublist xs) (d : ys.Pairwise (fun a b => ¬Same a b))
    (e : p=xs.length) (loss : p=ys.length+Δ) (H : Neighbourhood C N xs ys) :
    p≤Band.growth C 6*(G N)^10*(1+Δ+K xs+N*(G N)^2) := by
  have f := nonhex scale.1 ok sub d (e.symm.trans loss)
  exact Band.shapes loss (Gpos N) f H

/-- The lower bound on side length, squared to avoid irrational roots. -/
theorem sideBound (scale : Scale A N) (area : A*p=3*L^2) (pos : 0<A)
    (ok : ∀ r∈xs,Tile A r) (sub : ys.Sublist xs) (d : ys.Pairwise (fun a b => ¬Same a b))
    (e : p=xs.length) (loss : p=ys.length+Δ) (few : Δ≤1) (integers : K xs=0)
    (H : Neighbourhood C N xs ys) :
    p^3≤12*(3*Band.growth C 6)^2*(G p)^24*L^2 := by
  have f := nonhex scale.1 ok sub d (e.symm.trans loss)
  unfold Neighbourhood at H
  rw [integers] at f H
  obtain ⟨n,l⟩ := scaleBound scale pos
  have t : N^2*p≤12*L^2 := by
    have z := Nat.mul_le_mul_right p l
    rw [Nat.mul_assoc 4,area] at z;omega
  exact Band.side G Gpos Gmono n t loss few (A:=6) f H

/-- Combination, including existence of the rounded scale, with the
    normalization A = 3pM² at outer side pM. -/
theorem corollary (p M : Nat) (hp : 0<p) (hm : 0<M)
    (ok : ∀ r∈xs, Tile (3*p*M^2) r) (sub : ys.Sublist xs)
    (d : ys.Pairwise (fun a b => ¬Same a b))
    (e : p=xs.length) (loss : p=ys.length+Δ) :
    ∃ N, Scale (3*p*M^2) N ∧ F xs≤K xs+Δ+Limit N ∧
      ∀ C, Neighbourhood C N xs ys →
        p≤Band.growth C 6*(G N)^10*(1+Δ+K xs+N*(G N)^2) ∧
        (K xs=0 → Δ≤1 → p^3≤12*(3*Band.growth C 6)^2*(G p)^24*(p*M)^2) := by
  obtain ⟨N,w⟩ := rounded (3*p*M^2)
  refine ⟨N,w,nonhex w.1 ok sub d (e.symm.trans loss),?_⟩
  intro C H
  exact ⟨totalBound w ok sub d e loss H,fun g a =>
    sideBound w (by grind) (Nat.mul_pos (by omega) (Nat.pow_pos hm)) ok sub d e loss a g H⟩
end Shapes10
