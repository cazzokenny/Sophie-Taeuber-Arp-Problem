import Plus.StepLawSplit
open Poly Peel Gaps05 Density05
namespace Curve05
set_option maxHeartbeats 1500000
variable {p m : Nat} {i j : Int} {x y z : Rat}

theorem runScale (h : Run (left p i) (right p i j) x y z) :
    ∃ (t : Nat) (X Y Z : Int), Reduced t X ∧ Equations p i j t X Y Z ∧ sc t x X := by
  let f (n : Nat) := if n=0 then x else if n=1 then y else z
  obtain ⟨t,F,s⟩ := Zig.scales f 2
  have a : sc t x (F 0) := s.atI (by decide : 0≤2)
  have b : sc t y (F 1) := s.atI (by decide : 1≤2)
  have c : sc t z (F 2) := s.atI (by decide : 2≤2)
  have e : Equations p i j t (F 0) (F 1) (F 2) := by
    have r := h.first;have g := h.last
    unfold left at r;unfold right at g
    unfold sc at a b c
    constructor <;> apply Rat.intCast_inj.mp <;>
      simp only [Rat.intCast_pow,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_ofNat,
        Rat.intCast_natCast,a,b,c] <;> grind
  refine ⟨t,_,_,_,⟨s.pos,?_⟩,e,a⟩
  intro q hq d u
  have w : (q:Int)∣6*p*(t:Int)^2 := by
    obtain ⟨k,r⟩ := d
    exact ⟨6*p*q*(k:Int)^2,by rw [r,Int.natCast_mul];grind⟩
  have l := transfers hq e w
  have v := l.1.mp u
  have r := l.2.mp v
  apply s.prim q hq.1 d
  intro n
  rw [←s.flat n]
  rcases (show min n 2=0 ∨ min n 2=1 ∨ min n 2=2 by omega) with g|g|g
  · rwa [g]
  · rwa [g]
  rwa [g]

theorem normalRun (h : Parameters p i j) (k : Run (left p i) (right p i j) x y z) :
    ∃ (s : Nat) (a b c : Int), 0<s ∧ Normal p i j s a b c ∧ sc (2*s:Nat) x (a+b-c) := by
  obtain ⟨t,X,Y,Z,r,e,u⟩ := runScale k
  obtain ⟨s,rfl⟩ := even (unitLaws h.prime h.large).1 e h.il h.ir h.jl h.jr
  obtain ⟨v,w,f,d,g⟩ := align h.prime e
  obtain ⟨a,b,c,l,_,_,n⟩ := decompose h r f d g
  exact ⟨s,a,b,c,by have := r.1;omega,n,by rw [←l];exact u⟩
end Curve05
