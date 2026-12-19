import Plus.RectBound
open Contact Poly Peel
namespace Rect
set_option maxHeartbeats 1200000
/-- First projection is shortened at the outermost step. Swap axes at
each subsequent step. The factors are deliberately not reduced. -/
def pieces : Nat → (Nat × Nat) × (Nat × Nat)
  | 0 => ((1,1),(1,1))
  | k+1 => (((3+k)*(pieces k).2.1,(4+k)*(pieces k).2.2),(pieces k).1)
def ratio (f : Nat × Nat) (x u : Rat) := u*f.2=x*f.1
structure Filled (M : Nat) (x y : Rat) (k : Nat) (u v : Rat) (ts : List Box) : Prop where
  length : ts.length=k
  xside : 0<u ∧ u≤x
  yside : 0<v ∧ v≤y
  area : M*u*v=3
  correct : valid ts
  weightOne : equal M ts
  split : ∀ f g, total (corner u v::ts) (weight f g)=weight f g (corner x y)
  uvalue : ratio (pieces k).1 x u
  vvalue : ratio (pieces k).2 y v

variable {x y z u v : Rat} {M k : Nat} {ts : List Box}
theorem cut (hx : 0<x) (a : (M:Rat)*x*y=↑(4+k:Nat)) :
    ∃ z, 0<z ∧ z<x ∧ z*↑(4+k:Nat)=x*↑(3+k:Nat) ∧ (M:Rat)*y*z=↑(3+k:Nat) := by
  let A : Rat := ↑(3+k:Nat)
  let B : Rat := ↑(4+k:Nat)
  have p : 0<A := Rat.natCast_pos.mpr (by omega)
  have b : A<B := Rat.natCast_lt_natCast.mpr (by omega)
  have e : 0<B := by grind
  let z := x*A/B
  have f : z*B=x*A := Rat.div_mul_cancel (by grind)
  refine ⟨z,?_,?_,f,?_⟩
  · unfold z;rw [Rat.div_def];exact Rat.mul_pos (Rat.mul_pos hx p) (Rat.inv_pos.mpr e)
  · have g := Rat.mul_lt_mul_of_pos_left b hx
    by_cases h : z<x
    · exact h
    · have := Rat.mul_le_mul_of_nonneg_right (show x≤z by grind) (show 0≤B by grind);grind
  · apply canc e
    change ↑M*x*y=B at a
    change ↑M*y*z*B=A*B
    calc
      _ = ↑M*y*(z*B) := by grind
      _ = A*(↑M*x*y) := by rw [f];grind
      _ = _ := by rw [a]

theorem pieceSwap (h : Filled M y z k v u ts) (f g : Rat → Rat) :
    total (corner u v::ts.map Box.flip) (weight f g) = weight f g (corner z y) := by
  have r := h.split g f
  have a (es : List Box) :
      total (es.map Box.flip) (weight f g) = total es (weight g f) := by
    induction es with
    | nil => rfl
    | cons b bs ih =>
      rw [List.map_cons,cons,cons,ih]
      have t : weight f g b.flip=weight g f b := by simp only [weight,Box.flip];grind
      rw [t]
  change total ((corner v u::ts).map Box.flip) (weight f g)=_
  rw [a,r];simp only [weight,corner];grind

theorem insert (h : Filled M y z k v u ts) (hx : x≤1) (hy : 0<y) (j : y≤1)
    (l : z<x) (nz : 0<z) (a : (M:Rat)*x*y=↑(4+k:Nat))
    (c : z*↑(4+k:Nat)=x*↑(3+k:Nat)) (d : (M:Rat)*y*z=↑(3+k:Nat)) :
    Filled M x y (k+1) u v (⟨z,x,0,y⟩::ts.map Box.flip) := by
  refine ⟨by simp [h.length],⟨h.yside.1,by have := h.yside;grind⟩,h.xside,by have := h.area;grind,
    ?_,?_,?_,?_,h.uvalue⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl|w
    · dsimp only [Box.ok];grind
    exact flipValid h.correct _ w
  · intro e he
    rcases List.mem_cons.mp he with rfl|w
    · dsimp only [Box.w,Box.h]
      simp only [Rat.natCast_add,Rat.natCast_ofNat] at a d;grind
    exact flipEqual h.weightOne _ w
  · intro f g
    have b := pieceSwap h f g
    simp only [cons,weight,corner] at b ⊢
    grind
  · have g := h.vvalue
    unfold ratio at g ⊢
    dsimp only [pieces]
    rw [Rat.natCast_mul,Rat.natCast_mul]
    calc
      _ = u*↑(pieces k).2.2*↑(4+k:Nat) := by grind
      _ = z*↑(4+k:Nat)*↑(pieces k).2.1 := by rw [g];grind
      _ = _ := by rw [c];grind
end Rect
