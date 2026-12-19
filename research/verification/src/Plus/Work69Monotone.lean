import Plus.Work69Place
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Floor69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

/-- Extend the interval one column at a time. The primitive is the
exact triangular-cell antiderivative used by Poly.count_area. -/
theorem increasing {f : Int → Int} {a b : Int} (h : a≤b)
    (x : ∀i,a≤i → i<b → f i≤f (i+1)) : f a≤f b := by
  have y (n : Nat) (m : a+n≤b) : f a≤f (a+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Int.natCast_succ,←Int.add_assoc]
      exact Int.le_trans (ih (by omega)) (x _ (by omega) (by omega))
  have eq : a+((b-a).toNat:Int)=b := by omega
  simpa only [eq] using y (b-a).toNat (by omega)

theorem monoArea (a : p.ok) (b : q.ok) (l : Under p q) : p.area≤q.area := by
  have diff {x y : Int} (u : q.a≤x) (v : x≤y) (w : y≤q.b) : primitive q x≤primitive q y := by
    apply increasing v
    intro i s e
    have := column_length b (x:=i) (by omega)
    rw [step_area] at this
    omega
  have z (g : Box) (h : g.ok) : g.area=primitive g g.b-primitive g g.a := by
    rw [←count_area g h,telescope,show g.a+((g.b-g.a).toNat:Int)=g.b by unfold Box.ok at h;omega]
  rw [z p a,z q b]
  unfold Under at l
  have le : p.a<p.b := a.1
  have g := diff (Int.le_refl _) l.1 (by omega)
  have h := diff (by omega) l.2.1 (Int.le_refl _)
  have t : primitive q p.a-primitive p p.a≤primitive q p.b-primitive p p.b := by
    apply increasing (f:=fun i => primitive q i-primitive p i) (Int.le_of_lt le)
    intro i _ _
    have u := step_area q i
    have v := step_area p i
    simp only [Poly.upper,Poly.lower] at u v
    omega
  omega

#print axioms monoArea

end Floor69
