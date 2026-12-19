import Plus.SkewMonotone
open Std Lean.Grind Orientation.Four
namespace Frames39.Minty
open Slice
set_option maxHeartbeats 1700000
variable {K I J : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
def confined (s : List I) (x : Vec I K) := ∀ i,i∉s → x i=0
def spread (s : List I) (F : Vec I K → Vec J K) (y : Vec J K) :=
  ∀ f,linear f → (∀ x,confined s x → f (F x)=0) → f y=0

theorem range (s : List I) (F : Vec I K → Vec J K)
    (lin : ∀ x y t,F (move x y t)=move (F x) (F y) t)
    (y : Vec J K) (h : spread s F y) : ∃ x,confined s x ∧ F x=y := by
  classical
  induction s generalizing F y with
  | nil =>
    have zero : F (fun _ => 0)=(fun _ => 0) := by
      funext i
      have e := lin (fun _ => 0) (fun _ => 0) 1
      rw [show move (fun _ : I => (0:K)) (fun _ => 0) 1=(fun _ => 0) by
        funext;unfold move;grind] at e
      have g := congrFun e i;unfold move at g;grind
    refine ⟨fun _ => 0,fun _ _ => rfl,?_⟩
    rw [zero];funext j
    exact (h (fun z => z j) (fun _ _ _ => rfl) (by
      intro x k
      rw [show x=(fun _ => 0) by funext i;exact k i (by simp),zero])).symm
  | cons i l ih =>
    let v := axis K i
    have a : v i=1 := by simp [v,axis]
    have b : confined (i::l) v := by intro j k;unfold v axis;split <;> grind
    have inc (x : Vec I K) (u : confined l x) (t : K) :
        confined (i::l) (move x v t) := by
      intro j p
      have e := u j (by grind);have d := b j p;unfold move;grind
    have red (x : Vec I K) (u : confined (i::l) x) : confined l (move x v (-x i)) := by
      intro j p
      by_cases z : j=i
      · subst j;unfold move;rw [a];grind
      have k := u j (by simp [p,z]);have d := b j (by simp [p,z]);unfold move;grind
    by_cases z : ∃ j,F v j≠0
    · obtain ⟨j,n⟩ := z
      let c := (F v j)⁻¹
      have r : c*F v j=1 := Field.inv_mul_cancel n
      let proj := fun u : Vec J K => move u (F v) (-(u j*c))
      have pl (u w : Vec J K) (t : K) : proj (move u w t)=move (proj u) (proj w) t := by
        funext k;unfold proj move;grind
      have erase (u : Vec J K) (t : K) : proj (move u (F v) t)=proj u := by
        funext k;unfold proj move
        rw [show (u j+t*F v j)*c=u j*c+t*(c*F v j) by grind,r];grind
      have h0 : spread l (fun x => proj (F x)) (proj y) := by
        intro f j1 k
        apply h (fun u => f (proj u)) (by intro x y t;dsimp only;rw [pl,j1])
        intro x u
        have q := k _ (red _ u);dsimp only at q;rw [lin,erase] at q;exact q
      obtain ⟨x,px,m⟩ := ih (fun x => proj (F x)) (by intro x y t;dsimp only;rw [lin,pl]) _ h0
      refine ⟨_,inc x px ((y j-F x j)*c),?_⟩
      rw [lin];funext k
      have g := congrFun m k;dsimp only [proj,move] at g ⊢;grind
    have q : ∀ j,F v j=0 := fun j => Classical.byContradiction fun hz => z ⟨j,hz⟩
    have h0 : spread l F y := by
      intro f r k
      apply h f r
      intro x u
      have j := k _ (red _ u)
      rw [lin,show move (F x) (F v) (-x i)=F x by funext d;unfold move;rw [q];grind] at j
      exact j
    obtain ⟨x,u,e⟩ := ih F lin y h0
    exact ⟨x,fun j k => u j (by grind),e⟩
#print axioms range
end Frames39.Minty
