import Plus.SplitOrder
import Plus.Rational
open Contact Rect
namespace Fit20
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {p m n : Nat} {d s k i j a b : Int} {e v : Box} {xs ys zs : List Box}
  {q C D : Poly.Box} {ps : List Poly.Box} {X Y x y h w : Rat}

structure I where
  l : Int
  r : Int
  b : Int
  t : Int

def ix (d : Int) (x : Rat) := (x*d).floor
def grid (d : Int) (e : Box) : I := ⟨ix d e.l,ix d e.r,ix d e.b,ix d e.t⟩
def scaled (d : Int) (e : Box) (g : I) :=
  Peel.sc d e.l g.l ∧ Peel.sc d e.r g.r ∧ Peel.sc d e.b g.b ∧ Peel.sc d e.t g.t
def clear (d : Int) (xs : List Box) := ∀ e∈xs,scaled d e (grid d e)

theorem clearAll (xs : List Box) : Peel.eventually (fun d => clear d xs) := by
  induction xs with
  | nil => exact ⟨1,by decide,by simp [clear]⟩
  | cons e xs ih =>
    have c (x : Rat) : Peel.eventually (fun d => Peel.sc d x (ix d x)) := by
      apply (Peel.clearRat x).imp
      rintro d _ ⟨i,h⟩
      unfold ix;rw [←h,Rat.floor_intCast];exact h
    apply (((c e.l).both ((c e.r).both ((c e.b).both (c e.t)))).both ih).imp
    intro d _ g v h
    rcases List.mem_cons.mp h with rfl|m
    · exact g.1
    exact g.2 _ m

theorem le (u : 0<d) (f : Peel.sc d x a) (g : Peel.sc d y b) : x≤y ↔ a≤b := by
  constructor
  · intro l;apply Rat.intCast_le_intCast.mp
    rw [f,g];exact Rat.mul_le_mul_of_nonneg_right l (Rat.le_of_lt (Peel.castPos u))
  intro l
  by_cases i : y<x
  · have := g.lt f u i;omega
  grind

theorem test (u : 0<d) (f : Peel.sc d x a) (i : Int) :
    step ((i:Rat)/d) x=(if a≤i then 1 else 0) := by
  have g : Peel.sc d ((i:Rat)/d) i := (Rat.div_mul_cancel (by have := Peel.castPos u;grind)).symm
  unfold step;simp only [le u f g]

def cells (g : I) (i j : Int) := g.l≤i ∧ i<g.r ∧ g.b≤j ∧ j<g.t
instance (g : I) (i j : Int) : Decidable (cells g i j) := by unfold cells;infer_instance

def cover (xs : List Box) (X Y : Rat) :=
  ∀ f g,total xs (weight f g)=(f X-f 0)*(g Y-g 0)

theorem indicator (L R B T i j : Int) (v : L<R) (w : B<T) (P : Prop) [Decidable P] :
    (((if P ∧ L≤i ∧ i<R ∧ B≤j ∧ j<T then 1 else 0):Int):Rat)=
      (if P then (((if R≤i then 1 else 0)-(if L≤i then 1 else 0))*
        ((if T≤j then 1 else 0)-(if B≤j then 1 else 0)):Rat) else 0) := by
  split <;> simp only [Rat.intCast_one,Rat.intCast_zero] <;> grind

/-- Convert arbitrary rectangular moment identities to cell counts
in charts. The independent mask cuts out the two external triangles. -/
theorem chart (u : 0<d) (c : clear d xs) (g : cover xs X Y)
    (l : Peel.sc d X a) (r : Peel.sc d Y b)
    (f : I → Poly.Box) (t : Poly.Cell) (i j : Int) (P : Prop) [Decidable P]
    (ok : ∀ e∈xs,e.l<e.r ∧ e.b<e.t) (pos : 0<a ∧ 0<b)
    (h : ∀ e∈xs,(f (grid d e)).has t ↔ P ∧ cells (grid d e) i j) :
    Poly.mass t (xs.map (fun e => f (grid d e)))=
      (if P ∧ 0≤i ∧ i<a ∧ 0≤j ∧ j<b then 1 else 0) := by
  let F := step ((i:Rat)/d)
  let G := step ((j:Rat)/d)
  have eq (e : Box) (v : e∈xs) : ((f (grid d e)).ind t:Rat)=
      if P then weight F G e else 0 := by
    obtain ⟨la,ra,ba,ta⟩ := c _ v
    unfold Poly.Box.ind weight F G
    have oo := ok _ v
    have m := h _ v
    unfold cells at m
    rw [test u ra,test u la,test u ta,test u ba]
    have z : (grid d e).l<(grid d e).r := la.lt ra u (by grind)
    have w : (grid d e).b<(grid d e).t := ba.lt ta u (by grind)
    simp only [m]
    exact indicator _ _ _ _ _ _ z w P
  have add (ys : List Box) (k : ∀ e∈ys,e∈xs) :
      (Poly.mass t (ys.map (fun e => f (grid d e))):Rat)=if P then total ys (weight F G) else 0 := by
    induction ys with
    | nil => simp [Poly.mass,nil]
    | cons e ys ih =>
      rw [List.forall_mem_cons] at k
      rw [List.map_cons,Poly.mass,Rat.intCast_add,eq _ k.1,ih k.2,cons];split <;> grind
  apply Rat.intCast_inj.mp
  rw [add xs (by simp),g]
  unfold F G
  rw [test u l,test u r,test u (Peel.zero d),test u (Peel.zero d)]
  exact (indicator _ _ _ _ _ _ pos.1 pos.2 P).symm
end Fit20
