import Plus.SkewChamber
open Std Lean.Grind
namespace Frames39
open Minty Slice
set_option maxHeartbeats 1900000
variable {K I : Type} [Field K]
def mapsLin (F : Vec I K → Vec I K) := ∀ x y t,F (move x y t)=move (F x) (F y) t
theorem mapsLin.coord {F : Vec I K → Vec I K} (l : mapsLin F) :
    LinearProof.lin F := fun x y c i => congrFun (l x y c) i
theorem mapsLin.sub {F : Vec I K → Vec I K} (l : mapsLin F) (x y : Vec I K) :
    F (diff x y)=diff (F x) (F y) := funext (lin.sub F l.coord x y)

theorem splitting (s : List I) (F : Vec I K → Vec I K) (l : mapsLin F) :
    ∃ T : Vec I K → Vec I K,mapsLin T ∧ ∀ x,confined s x → F (T (F x))=F x := by
  classical
  induction s generalizing F with
  | nil =>
    refine ⟨fun _ _ => 0,?_,?_⟩
    · intro x y t;funext i;dsimp only [move];grind
    intro x hx;rw [show x=(fun _ => 0) by funext i;exact hx i (by simp)]
  | cons i s ih =>
    let v := axis K i
    have vi : v i=1 := by simp [v,axis]
    have red (x : Vec I K) (h : confined (i::s) x) : confined s (move x v (-x i)) := by
      intro j hj
      by_cases e : j=i
      · subst j;unfold move;rw [vi];grind
      have z := h j (by simp [hj,e]);dsimp only [v,axis,move];rw [if_neg e,z];grind
    by_cases a : ∃ j,F v j≠0
    · obtain ⟨j,b⟩ := a
      let c := (F v j)⁻¹
      have cj : c*F v j=1 := Field.inv_mul_cancel b
      let P := fun y : Vec I K => move y (F v) (-(y j*c))
      have pl : mapsLin P := by
        intro x y t;funext r;dsimp only [P,move];grind
      have kill (x : Vec I K) (t : K) : P (move x (F v) t)=P x := by
        funext r;dsimp only [P,move]
        rw [show (x j+t*F v j)*c=x j*c+t*(c*F v j) by grind,cj];grind
      obtain ⟨G,g,u⟩ := ih (fun x => P (F x)) (by intro x y t;dsimp only;rw [l,pl])
      refine ⟨fun y => move (G (P y)) v ((y j-F (G (P y)) j)*c),?_,?_⟩
      · intro x y t;dsimp only;rw [pl,g,l];funext r;dsimp only [move];grind
      intro x h
      have k := u _ (red x h)
      rw [l,kill] at k
      rw [l]
      funext r
      have m := congrFun k r
      change F (G (P (F x))) r + (-(F (G (P (F x))) j*c))*F v r =
        F x r+ (-(F x j*c))*F v r at m
      dsimp only [move];grind
    have q : ∀ j,F v j=0 := fun j => Classical.byContradiction fun n => a ⟨j,n⟩
    obtain ⟨G,g,b⟩ := ih F l
    refine ⟨G,g,?_⟩
    intro x h
    have u := b _ (red x h)
    rw [l,show move (F x) (F v) (-x i)=F x by funext j;unfold move;rw [q];grind] at u
    exact u
#print axioms splitting
end Frames39
