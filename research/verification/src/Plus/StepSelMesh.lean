import Plus.StepSelCompletion
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000

namespace Arch
def mesh (n : Nat) : Rat := 1/((n:Rat)+1)

theorem meshPos (n : Nat) : 0<mesh n := by
  have h := Rat.natCast_le_natCast.mpr (Nat.zero_le n)
  exact (Rat.lt_div_iff (by grind : 0<(n:Rat)+1)).mpr (by grind)

theorem fine {r : Rat} (l : 0<r) : ∃ N : Nat,∀ n,N≤n → mesh n<r := by
  obtain ⟨N,w⟩ := Density05.arch (1/r)
  refine ⟨N,fun n k => ?_⟩
  have m := Rat.natCast_le_natCast.mpr k
  have := Rat.natCast_le_natCast.mpr (Nat.zero_le n)
  apply (Rat.div_lt_iff (by grind : 0<(n:Rat)+1)).mpr
  have v := (Rat.div_lt_iff l).mp (show 1/r<(n:Rat)+1 by grind)
  grind

theorem meshZero : Towards mesh (constant 0).val := by
  intro r l
  obtain ⟨N,g⟩ := fine l
  refine ⟨N,fun n _ k _ => ?_⟩
  have := g _ k;have := meshPos n
  unfold Near;dsimp only [constant];grind

theorem strictSquare {x y : Rat} (l : 0≤x) (u : x<y) : x*x<y*y := by
  have := Rat.mul_pos (show 0<y-x by grind) (show 0<y+x by grind)
  grind

theorem meshRoot {r : Rat} (l : 0<r) (n : Nat) :
    ∃ x : Rat,0≤x ∧ x*x≤r ∧ r<(x+mesh n)*(x+mesh n) := by
  have p := meshPos n
  obtain ⟨k,v⟩ := Density05.arch ((r+1)/mesh n)
  have q := (Rat.div_lt_iff p).mp v
  have g := Rat.mul_pos l l
  have w := strictSquare (x:=r+1) (by grind) q
  have h : ∃ m : Nat,r<(m*mesh n)*(m*mesh n) := ⟨k,by grind⟩
  obtain ⟨m,t,c⟩ := Zig.minimum h
  cases m with
  | zero => simp at t;grind
  | succ m =>
    have z := c m (by omega)
    refine ⟨m*mesh n,Rat.mul_nonneg (by have := Rat.natCast_le_natCast.mpr (Nat.zero_le m);grind)
        (by grind),by grind,?_⟩
    rw [Rat.natCast_add,show ((1:Nat):Rat)=1 by decide] at t
    rw [show ((m:Rat)+1)*mesh n=m*mesh n+mesh n by grind] at t
    exact t

theorem rootDistance {x y r s : Rat} (k : 0≤x) (l : 0<s)
    (v : r<(x+s)*(x+s)) (w : y*y≤r) : y<x+s := by
  by_cases h : x+s<y
  · have := strictSquare (by grind : 0≤x+s) h;grind
  by_cases e : y=x+s
  · rw [e] at w;grind
  grind

theorem rootStream {r : Rat} (l : 0<r) :
    ∃ s : Sequence,∀ n, s.val n*s.val n≤r ∧ r<(s.val n+mesh n)*(s.val n+mesh n) := by
  let f (n : Nat) := Classical.choose (meshRoot l n)
  have v (n : Nat) : 0≤f n ∧ f n*f n≤r ∧ r<(f n+mesh n)*(f n+mesh n) :=
    Classical.choose_spec (meshRoot l n)
  refine ⟨⟨f,?_⟩,fun n => (v n).2⟩
  intro e k
  obtain ⟨N,u⟩ := fine k
  refine ⟨N,fun m n g h => ?_⟩
  have a := rootDistance (v m).1 (meshPos m) (v m).2.2 (v n).2.1
  have b := rootDistance (v n).1 (meshPos n) (v n).2.2 (v m).2.1
  have := u m g;have := u n h
  unfold Near;grind
end Arch
end Sel05
