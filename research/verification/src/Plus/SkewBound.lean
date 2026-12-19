import Plus.SkewInterior
open Std Lean.Grind
namespace Frames39.Slice
set_option maxHeartbeats 1450000
variable {K I : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem boundedLinear (f : (I → K) → K) (B : K)
    (lin : ∀ x y t,f (move x y t)=f x+t*f y) (L : List I) :
    ∃ T,∀ x, (∀ i, -B≤x i ∧ x i≤B) → (∀ i,i∉L → x i=0) → f x≤T := by
  classical
  induction L with
  | nil =>
    refine ⟨f (fun _ => 0),?_⟩
    intro x _ z;rw [show x=(fun _ => 0) by funext i;exact z i (by simp)];grind
  | cons a l ih =>
    obtain ⟨t,u⟩ := ih
    let v := fun i => if i=a then (1:K) else 0
    refine ⟨t+(if 0≤f v then B*f v else (-B)*f v),?_⟩
    intro x h b
    let y := fun i => if i=a then 0 else x i
    have z : x=move y v (x a) := by
      funext i;unfold move y v;split <;> grind
    have d := u y (by intro i;have := h i;unfold y;split <;> grind)
      (by intro i g;unfold y;split
          · rfl
          · rename_i r;exact b i (by simp [r,g]))
    have g := congrArg f z;rw [lin] at g
    split
    · rename_i p;have := OrderedRing.mul_le_mul_of_nonneg_right (h a).2 p;grind
    · rename_i p
      have := OrderedRing.mul_le_mul_of_nonneg_right (h a).1 (show 0≤ -f v by grind)
      grind

def bounded (m : Slice I K) (c : I → K) := ∃ B,∀ x,m.points x →
  (∀ i,0<c i*x i) → ∀ i,-B≤x i ∧ x i≤B
structure Bilinear (m : Slice I K) : Prop where
  cancel : ∀ x y,m.omega (diff x y) y=m.omega x y
  rhs : ∀ v x y t,m.omega v (move x y t)=m.omega v x+t*m.omega v y
variable {m : Slice I K} {c : I → K}

theorem totalPlus (L : List I) (f g : I → K) :
    total L (fun i => f i+g i)=total L f+total L g := by
  induction L with
  | nil => simp [total];grind
  | cons i l ih => simp only [total,List.map_cons,List.sum_cons] at *;grind

theorem uniformBound (a : Affine m) (d : Bilinear m) (b : m.bounded c) (A : K) :
    ∃ T,∀ x,m.points x → (∀ i,0<c i*x i) → m.boundTerm A c x≤T := by
  obtain ⟨B,g⟩ := b
  let w := fun x i => m.R c i*m.R x i+m.S c i*m.S x i
  let f := fun x => total m.faces (w x)+m.omega c x
  have lin (x y : I → K) (t : K) : f (move x y t)=f x+t*f y := by
    have e : w (move x y t) = fun i => w x i+t*w y i := by
      funext i;unfold w;rw [a.first,a.second];grind
    unfold f;rw [e,totalPlus,sumScale,d.rhs];grind
  obtain ⟨T,k⟩ := boundedLinear f B lin m.faces
  refine ⟨total m.faces (fun _ => A)+T,?_⟩
  intro x p h
  have r := k x (g _ p h) (fun i l => False.elim (l (m.all i)))
  have z : (fun i => A+m.R c i*m.R x i+m.S c i*m.S x i)=fun i => A+w x i := by
    funext i;unfold w;grind
  unfold boundTerm;rw [z,totalPlus,d.cancel];unfold f at r;grind
#print axioms uniformBound
end Frames39.Slice
