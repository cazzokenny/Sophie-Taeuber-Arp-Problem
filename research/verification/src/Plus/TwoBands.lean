import Plus.Columns
open Contact Poly Peel
namespace Thin
set_option maxHeartbeats 1600000
variable {k : Nat} {δ : Rat} {xs : List Band} {a b : Band}
theorem flatSum (u : ∀ c∈xs, Band.flat c) (x : Rat) : total xs (sign x)=0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.forall_mem_cons,Band.flat] at u
    rw [cons,ih u.2];unfold sign;rw [u.1.1,u.1.2];grind

theorem options (u : a.valid δ) (x : Rat) :
    (x<a.l ∧ sign x a=0) ∨ (a.l≤x ∧ x<a.m ∧ sign x a=1) ∨
    (a.m≤x ∧ x<a.v ∧ sign x a=0) ∨ (a.v≤x ∧ x<a.r ∧ sign x a= -1) ∨
    (a.r≤x ∧ sign x a=0) := by
  unfold Band.valid at u;unfold sign step;grind

def balanced (a b : Band) :=
  ∀ x : Rat, 0≤x → x<1 → sign x a+sign x b= -1

theorem trichotomy (u : a.valid δ) (v : b.valid δ) (h : balanced a b)
    (x : Rat) (l : 0≤x) (r : x<1) :
    ((a.v≤x ∧ x<a.r) ∧ ¬(b.v≤x ∧ x<b.r)) ∨
    ((b.v≤x ∧ x<b.r) ∧ ¬(a.v≤x ∧ x<a.r)) := by
  have j := h x l r
  have m := options u x;have n := options v x
  unfold Band.valid at u v;grind (splits:=60)

theorem falling (u : a.valid δ) (v : b.valid δ) (h : balanced a b) (w : ¬a.flat) :
    a.l=a.m ∧ a.v<a.r := by
  have m := options u a.l;have n := options v a.l
  unfold Band.flat at w;unfold Band.valid at u v
  have j := h a.l (by grind) (by grind)
  grind (splits:=40)

def order (a b : Band) :=
  a.l=0 ∧ a.m=0 ∧ a.v=0 ∧ 0<a.r ∧ a.r<1 ∧ b.m=b.l ∧ b.v=a.r ∧ b.r=1

theorem ordered (u : a.valid δ) (v : b.valid δ) (h : balanced a b)
    (w : ¬a.flat) (z : ¬b.flat) (p : a.v≤0) : order a b := by
  have l := falling u v h w
  have r := falling v u (by intro x s t;have := h x s t;grind) z
  have t := trichotomy u v h
  unfold Band.valid at u v
  have c := t b.v (by grind) (by grind)
  have d := t a.r (by grind)
  have e := t b.r (by grind)
  unfold order;grind (splits:=45)

theorem arrange (u : a.valid δ) (v : b.valid δ)
    (w : ¬a.flat) (z : ¬b.flat) (s : ∀ c∈xs,Band.flat c)
    (h : Cover k δ (a::b::xs)) (d : 0<δ) : order a b ∨ order b a := by
  have r : balanced a b := by
    intro x y e
    have t := (balances h d x).1
    rw [cons,cons,flatSum s] at t
    have k1 : sign x (board k δ)= -1 := by unfold sign board step;dsimp;grind
    grind
  have t := trichotomy u v r 0 (by grind) (by grind)
  rcases t with t|t
  · exact .inl (ordered u v r w z t.1.1)
  · exact .inr (ordered v u (by intro x p f;have := r x p f;grind) z w t.1.1)
end Thin
