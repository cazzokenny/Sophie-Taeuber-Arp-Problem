import Plus.MintyRange
open Std Lean.Grind Orientation.Four
namespace Frames39.Model
open Minty Slice
set_option maxHeartbeats 1250000
variable {K I : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {m : Slice I K}
def extend (x : Vec I K) (c : K) : Vec (Option I) K
  | none => c
  | some i => x i

theorem asHalfspaces (M : Model m) : determined m.points := by
  intro x tests
  let F := fun u => extend (M.W u) (M.side u)
  have l (u v : Vec I K) (t : K) : F (move u v t)=move (F u) (F v) t := by
    change extend (M.W (LinearProof.plus u t v)) (M.side (LinearProof.plus u t v))=_
    funext i;cases i with
    | none => exact M.length _ _ _
    | some j => exact M.lw _ _ _ _
  have e : spread m.faces F (extend x 1) := by
    intro f h k
    let g := fun y => f (extend y 1)
    have z : affine g := by
      intro u v t
      have eq : extend (move u v t) 1=move (extend u 1)
          (diff (extend v 1) (extend (fun _ => 0) 1)) t := by
        funext i;cases i <;> dsimp only [extend,diff,move] <;> grind
      unfold g;rw [eq,h,h.subtract]
    have r (u : Vec I K) (a : m.points u) : g u=0 := by
      obtain ⟨v,w,d⟩ := (M.frame _).mp a
      have p := k v (fun i b => False.elim (b (m.all i)))
      unfold F at p;rw [w,d] at p;exact p
    have a := tests g z (by intro y hy;rw [r _ hy];grind)
    have b := tests (fun y => -g y) (by intro u v t;dsimp only;rw [z];grind)
      (by intro y hy;dsimp only;rw [r _ hy];grind)
    change g x=0;grind
  obtain ⟨u,_,r⟩ := Minty.range _ F l _ e
  exact (M.frame _).mpr ⟨u,funext fun i => congrFun r (some i),congrFun r none⟩
#print axioms asHalfspaces
end Frames39.Model
