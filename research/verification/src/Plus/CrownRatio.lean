import Plus.CrownChain
namespace Count15
open Narrow Patch15 Strip
set_option maxHeartbeats 2700000
set_option linter.unusedSectionVars false
variable {p : Nat} {k R W L x y w m A r i j z a b s t : Int} {ps qs ts : List Key}

/-- Clear denominators in d = 24 a²/(p b²) before testing a relative position. -/
def Yeq (D C i j u v : Int) := D*u^2*(v-u)=C*v^2*(j*v-(i+j)*u)
def Beq (D C i j u v : Int) := D*u*(v-u)=C*v*(i*v-(i+j)*u)
def Root (E : Int → Int → Prop) := ∃u v, 0<u ∧ u<v ∧ E u v
def Six (p : Nat) (a b : Int) :=
  (∃j : Int, 1≤j ∧ j≤2 ∧ Root (Yeq (24*a^2) (p*b^2) 1 j)) ∨
  (∃i j : Int, 1≤i ∧ i≤2 ∧ 1≤j ∧ j≤2 ∧ Root (Beq (24*a^2) (p*b^2) i j))

theorem fromY {D C : Int} (e : (x-s)*t=i*A) (h : s*(s+2*t)=2*j*A)
    (n : 2*A*D=x^2*C) : Yeq D C i j s x := by
  have j1 : s^2*(x-s)=2*A*(j*x-(i+j)*s) := by grind
  unfold Yeq
  rw [Int.mul_assoc D,j1]
  grind

theorem fromBase {D C : Int} (e : s*(2*r-s)=2*i*A) (h : x*(2*r-x)=2*(i+j)*A)
    (n : 2*A*D=x^2*C) (l : 0<A) : Beq D C i j s x := by
  have t : x*s*(x-s)=2*A*(i*x-(i+j)*s) := by grind
  unfold Beq
  apply Int.eq_of_mul_eq_mul_left (show 2*A≠0 by omega)
  grind

def Ratio (R x a b : Int) := 0<a ∧ 0<b ∧ x*b=48*R*a

theorem normalize (f : Frame p k R W L) (e : Ratio R x a b) :
    2*(L*p)*(24*a^2)=x^2*(p*b^2) := by
  rw [f.area]
  have := congrArg (· ^ 2) e.2.2
  grind

theorem six (f : Frame p k R W L) (h : Hit (L*p) x) (e : Ratio R x a b) :
    Six p a b := by
  have pos := Int.mul_pos f.light.2.2.1 (show (0:Int)<p by have := f.large;omega)
  rcases h with ⟨s,t,j,u,v,_,l,r,c,d⟩|⟨s,r,i,j,u,v,g,h,l,z,c,d⟩
  · rw [←Int.one_mul (L*p)] at c
    exact .inl ⟨j,l,r,s,x,u,v,fromY c d (normalize f e)⟩
  exact .inr ⟨i,j,g,h,l,z,s,x,u,v,fromBase c d (normalize f e) pos⟩

theorem shorten (e : Ratio R x a b) (l : 0<m) (g : y*(m+1)=x*m) :
    Ratio R y (a*m) (b*(m+1)) := by
  obtain ⟨r,t,q⟩ := e
  exact ⟨Int.mul_pos r l,Int.mul_pos t (by omega),by grind⟩
end Count15
