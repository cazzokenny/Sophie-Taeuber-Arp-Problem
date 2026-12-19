import Plus.StepArmSize
open Poly Peel Junction
open Few (SepX SepY SepZ Part Central)
namespace Arm05
set_option maxHeartbeats 2200000
variable {p q r : Box} {s w h : Int} {k : Nat}


theorem safeOf {a b t l : Nat} (bp : 0<b) (lt : 6*b^2≤k*a^2)
    (rt : t=1 ∨ t=k) (eq : k*l=6*t*b^2) (ok : check t a l=true) (v : (b:Int)*w=a*s) :
    Safe s k w := by
  refine ⟨?_,a,b,t,l,bp,v,rt,eq,ok⟩
  have n : 6*(b:Int)^2≤(k:Int)*a^2 := by exact_mod_cast lt
  have y : 0≤s^2 := by
    rcases Int.le_total s 0 with u|u
    · have := Int.mul_nonneg (show 0≤-s by omega) (show 0≤-s by omega);grind
    rw [Int.pow_succ,Int.pow_one];exact Int.mul_nonneg u u
  have z := Int.mul_le_mul_of_nonneg_right n y
  have f := congrArg (fun x : Int => (k:Int)*x^2) v;dsimp only at f
  have p : 0<(b:Int)^2 := by rw [Int.pow_succ,Int.pow_one];exact Int.mul_pos (by omega) (by omega)
  exact Int.le_of_mul_le_mul_left (a:=(b:Int)^2) (by grind) p

def Fourth (s : Int) (k : Nat) (w h : Int) :=
  ((k=13 ∨ k=17) ∧ (k:Int)*w=12*s ∧ h=s) ∨ (k=17 ∧ 17*w=15*s ∧ 5*h=4*s)

def Third (s : Int) (k : Nat) (w h : Int) :=
  ((k=13 ∨ k=17) ∧ (k:Int)*w=9*s ∧ h=s) ∨
  ((k=13 ∨ k=17) ∧ (k:Int)*w=12*s ∧ 4*h=3*s) ∨
  (k=17 ∧ 17*w=15*s ∧ 5*h=3*s) ∨ (k=17 ∧ 68*w=45*s ∧ 5*h=4*s)

theorem Fourth.smaller {x y : Int} (t : Fourth s k w h)
    (e : (4*x=3*w ∧ y=h) ∨ (x=w ∧ 4*y=3*h)) : Third s k x y := by
  rcases t with ⟨k0,a,b⟩|⟨rfl,a,b⟩
  · rcases e with ⟨f,g⟩|⟨f,g⟩
    · exact .inl ⟨k0,by rcases k0 with rfl|rfl <;> norm_cast at a ⊢ <;> omega,by omega⟩
    exact .inr (.inl ⟨k0,by rw [f,a],by omega⟩)
  rcases e with ⟨f,g⟩|⟨f,g⟩
  · exact .inr (.inr (.inr ⟨rfl,by omega,by omega⟩))
  exact .inr (.inr (.inl ⟨rfl,by omega,by omega⟩))

theorem Third.size (t : Third s k w h) (hp : IsPrime k) (l : 11≤k)
    (a : 0<s) (b : 0<w) (c : 0<h) (m : (k:Int)*(w*h)=9*s^2) : Size s k w h := by
  refine ⟨hp,l,a,b,c,?_⟩
  rcases t with ⟨_,e,f⟩|v
  · exact .inl (.inl ⟨e,f⟩)
  refine .inr ⟨m,?_⟩
  rcases v with ⟨rfl|rfl,e,f⟩|⟨rfl,e,f⟩|⟨rfl,e,f⟩
  · exact ⟨safeOf (b:=13) (a:=12) (t:=1) (l:=78) (by decide) (by decide)
      (by decide) (by decide) (by decide) e,
      safeOf (b:=4) (a:=3) (t:=13) (l:=96) (by decide) (by decide)
        (by decide) (by decide) (by decide) f⟩
  · exact ⟨safeOf (b:=17) (a:=12) (t:=1) (l:=102) (by decide) (by decide)
      (by decide) (by decide) (by decide) e,
      safeOf (b:=4) (a:=3) (t:=17) (l:=96) (by decide) (by decide)
        (by decide) (by decide) (by decide) f⟩
  · exact ⟨safeOf (b:=17) (a:=15) (t:=1) (l:=102) (by decide) (by decide)
      (by decide) (by decide) (by decide) e,
      safeOf (b:=5) (a:=3) (t:=17) (l:=150) (by decide) (by decide)
        (by decide) (by decide) (by decide) f⟩
  exact ⟨safeOf (b:=68) (a:=45) (t:=1) (l:=1632) (by decide) (by decide)
      (by decide) (by decide) (by decide) e,
      safeOf (b:=5) (a:=4) (t:=17) (l:=150) (by decide) (by decide)
        (by decide) (by decide) (by decide) f⟩
#print axioms Third.size

end Arm05
