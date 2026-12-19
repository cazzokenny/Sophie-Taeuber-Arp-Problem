import Plus.SplitLocal
open Contact Rect
namespace Split20
set_option maxHeartbeats 2500000
variable {x y z a b c S t w h : Rat} {xs ys : List Box} {n m : Nat}
open Two20
variable {p q k : Nat}

def sign (n : Nat) (x : Rat) := if n%2=0 then x else x⁻¹

/-- R can be the local ring or its maximal ideal. Changing the
orientation replaces a span by its inverse. -/
theorem Column.parity (o : p%2=1) (h : 0<amount p) (R : Rat → Prop)
    (mul : ∀ {u v},R u → O 2 v → R (u*v))
    (g : Column (amount p) 2 n x y xs) (v : R (sign n x)) :
    ∀ e∈xs,R (sign n e.w) ∧ R (sign (n+1) e.h) := by
  have ca := amountAtTwo o
  induction g with
  | cap x y u j f =>
    intro e a
    have z : e=⟨0,x,0,y⟩ := by simpa using a
    subst e
    simp only [Box.w,Box.h,show x-0=x by grind,show y-0=y by grind]
    refine ⟨v,?_⟩
    change R x⁻¹ at v
    change R y
    rw [legRatio f u,Rat.mul_comm]
    exact mul v (ca.1.add (by simpa using O.natural 2 2))
  | @cut x y z n xs u i f tail ih =>
    have t : x*z=(n:Rat)*amount p+2 := by rw [Rat.mul_comm,tail.product]
    have j : R (sign n z) := by
      unfold sign at v ⊢
      split
      next a =>
        rw [if_neg (by omega)] at v
        rw [legRatio t u,Rat.mul_comm]
        exact mul v ((costParity o n).1 a).reg
      next a =>
        have nn := Rat.mul_nonneg (show 0≤(n:Rat) from Rat.natCast_nonneg) (show 0≤amount p by grind)
        rw [if_pos (by omega)] at v
        rw [legInverse t (by grind)]
        exact mul v ((costParity o n).2 (by omega))
    intro e a
    rcases List.mem_cons.mp a with rfl|a
    · simp only [Box.w,Box.h,show x-0=x by grind]
      refine ⟨v,?_⟩
      unfold sign at v ⊢
      split
      next k =>
        rw [if_neg (by omega)] at v
        rw [legRatio f u,Rat.mul_comm]
        exact mul v ca.1
      next k =>
        rw [if_pos (by omega)] at v
        rw [legInverse f h]
        exact mul v ca.2
    obtain ⟨d,e,rfl⟩ := List.mem_map.mp a
    obtain ⟨l,r⟩ := ih j _ e
    exact ⟨r,by change R (sign (n+1+1) d.w);unfold sign at l ⊢;simpa only [show (n+1+1)%2=n%2 by omega] using l⟩

theorem across (r : p=3*m+2) (l : 3≤m) (o : m%2=1) {i : choices m}
    (H : Built p i xs ys) (e d : Box) (u : e∈xs) (v : d∈ys) : e.w≠d.w := by
  obtain ⟨a,b,_⟩ := scales r l
  have q : p%2=1 := by omega
  have j := ranges o i
  have k := initialColour q a b (left i)
  have t := initialColour q a b (right i)
  have f := H.first.parity q a (tiny 2) (fun h g => h.mul g)
  have g := H.second.parity q a (O 2) (fun h g => h.mul g)
  unfold colour at k t
  unfold sign at f g
  rw [if_pos j.2.2.1] at k
  rw [if_neg (by omega)] at t
  simp only [if_pos j.2.2.1] at f
  simp only [if_neg (show right i%2≠0 by omega)] at g
  have h := (H.first.boxes.2 _ u).1
  unfold inside at h
  intro w
  have w1 := (g t d v).1
  rw [←w] at w1
  exact incompatible (by decide) (show 0<e.w by unfold Box.w;grind) (f k e u).1 w1
end Split20
