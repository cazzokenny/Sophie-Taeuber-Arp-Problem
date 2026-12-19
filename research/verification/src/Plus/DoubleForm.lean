import Plus.DoubleCases
open Contact Poly Peel
namespace Fork
set_option maxHeartbeats 1700000
structure Domain (h u v : Rat) : Prop where
  lo : 0<h
  hi : h≤1
  pos : 0<v
  sort : v≤u
  gap : u+v<1+h

def tip (h u : Rat) := 2*u*(u+1-h)-(max (u-h) 0)^2-(max (u-1) 0)^2
def roof (h u v : Rat) :=
  2*h+h^2-(u^2-(max (u-h) 0)^2)-(v^2-(max (v-h) 0)^2)

structure Fit (k : Nat) (h u v : Rat) (i j w : Nat) : Prop where
  left : (k:Rat)*tip h u=6*i
  right : (k:Rat)*tip h v=6*j
  above : (k:Rat)*roof h u v=6*w

def Compatible (k : Nat) (h u v : Rat) :=
  ∃ i j w : Nat, 0<i ∧ 0<j ∧ 0<w ∧ i+j+w<k ∧ Fit k h u v i j w
def Main (k : Nat) (h u v : Rat) :=
  ∃ U V M : Nat, 0<V ∧ V≤U ∧ U+V≤k ∧ U*V=k*M ∧
    U%3=M%3 ∧ V%3=M%3 ∧ (k:Rat)*u=U ∧ (k:Rat)*v=V ∧ (k:Rat)*h=↑(U+V:Nat)
def Rare (k : Nat) (h u v : Rat) := 7*h=3 ∧ 7*u=4 ∧ 7*v=4 ∧ 14∣k

variable {k i j w q : Nat} {h u v : Rat}
theorem Fit.localized (f : Junction.Free k) (a : Fit k h u v i j w) (p : IsPrime q) :
    soft q (tip h u) ∧ soft q (tip h v) ∧ soft q (roof h u v) ∧
    soft q (tip h u/2) ∧ soft q (tip h v/2) := by
  obtain ⟨l,r,t⟩ := a
  have l1 := Rat.div_mul_cancel (a:=tip h u) (show (2:Rat)≠0 by grind)
  have r1 := Rat.div_mul_cancel (a:=tip h v) (show (2:Rat)≠0 by grind)
  refine ⟨fixed p f (2*i) ?_,fixed p f (2*j) ?_,fixed p f (2*w) ?_,fixed p f i ?_,fixed p f j ?_⟩
  all_goals simp only [Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_natCast]
  all_goals try grind
  all_goals first
    | exact canc (show (0:Rat)<2 by grind) (by
        rw [show (k:Rat)*(tip h u/2)*2=k*(tip h u/2*2) by grind,l1];grind)
    | exact canc (show (0:Rat)<2 by grind) (by
        rw [show (k:Rat)*(tip h v/2)*2=k*(tip h v/2*2) by grind,r1];grind)

theorem smallBranch (f : Junction.Free k) (a : Fit k h u v i j w)
    (b : Domain h u v) (d : u≤h) : u+v=h := by
  obtain ⟨h1,h2,g1,g2,g3⟩ := b
  let r := u+v+1-h
  have z (q : Nat) (p : IsPrime q) : O q r := by
    obtain ⟨l,m,t,L,R⟩ := Fit.localized f a p
    have l1 := Rat.div_mul_cancel (a:=tip h u) (show (2:Rat)≠0 by grind)
    have r1 := Rat.div_mul_cancel (a:=tip h v) (show (2:Rat)≠0 by grind)
    apply first (d:=u-v) (b:=1-h) p
    · apply (l.add m).change
      unfold r tip
      rw [show max (u-h) 0=0 by grind,show max (v-h) 0=0 by grind,
          show max (u-1) 0=0 by grind,show max (v-1) 0=0 by grind];grind
    · apply (L.sub R).change
      unfold r;unfold tip at l1 r1 ⊢
      rw [show max (u-h) 0=0 by grind,show max (u-1) 0=0 by grind] at l1 ⊢
      rw [show max (v-h) 0=0 by grind,show max (v-1) 0=0 by grind] at r1 ⊢
      grind
    · apply (((mild (threeO q)).sub t).sub (L.add R)).change
      unfold r roof;unfold tip at l1 r1 ⊢
      rw [show max (u-h) 0=0 by grind,show max (u-1) 0=0 by grind] at l1 ⊢
      rw [show max (v-h) 0=0 by grind,show max (v-1) 0=0 by grind] at r1 ⊢
      grind
  obtain ⟨n,e⟩ := Thin.whole (show 0<r by unfold r;grind) z
  unfold r at e
  have u1 : 0<n := Rat.natCast_pos.mp (by grind)
  have u2 : n<2 := Rat.natCast_lt_natCast.mp (by rw [Rat.natCast_ofNat];grind)
  rw [show n=1 by omega] at e;simp at e;grind
end Fork
