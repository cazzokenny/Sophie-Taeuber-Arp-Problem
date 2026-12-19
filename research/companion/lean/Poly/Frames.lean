import Std
open Std Lean.Grind
namespace Frames
theorem counts (k t y : Nat) (h : t+y=2*k-2) (g : 4*k=4+2*t+3*y) :
    y=0 := by omega
theorem size (k a b : Nat) (h : 3 ≤ k) (v : a+b=k+3)
    (l : 3*a ≤ 2*k+2) (r : 3*b ≤ 2*k+2) :
    (k=5 ∧ a=4 ∧ b=4) ∨ 7 ≤ k := by omega
theorem discriminant (x : Int) : 5*(5*x^2-4*x+1)=(5*x-2)^2+1 := by grind
theorem dualGap (r rc n p q : Int)
    (g : p+q=2*n) :
    (p-n+rc)+(q-n+r)-n=r+rc-n := by omega
theorem synchronous (hi lo delta : Int) (g : 2*(hi-lo) ≤ delta)
    (h : delta ≤ 1) (s : lo ≤ hi) : hi=lo := by omega
theorem marked (r c h K : Nat) (b : r-1 ≤ 2*K+c)
    (d : c ≤ K) (e : 2*K ≤ h) : 2*((r-1+2)/3) ≤ h := by omega
variable {R : Type} [CommRing R]
theorem widthIdentity (u v a r t : R) :
    (u-v)*(v*(a+r^2)-u*(a+t^2))-u*v*(r-t)^2 =
    -a*(u-v)^2-(v*r-u*t)^2 := by grind
theorem skew (u v z y a b p q : R)
    (f : u*z-a^2=3*p^2) (g : v*y-b^2=3*q^2)
    (h : (u+v)*(z+y)-(a+b)^2=3*(p+q)^2) :
    u*y-a*b-3*p*q = -(v*z-b*a-3*q*p) := by grind
theorem torsionPair (U V n : R) (g : U^4+V^4=2*n^2) :
    (4*U*n)^2=(2*U^2)^3+4*(2*U^2)*V^4 := by
  have h := congrArg (fun z => 8*U^2*z) g
  dsimp at h
  grind
theorem descent (x y f l m c : R) :
    (c*f*x)*((c*f*x)^2+(c*l)*(c*f*x)*y+c^2*f*m*y^2)*y =
    (c*f)^2*(c*x*y*(f*x^2+l*x*y+m*y^2)) := by grind
theorem quartic (x y A B d : R) (f : d*y=B) :
    d*(d*x^4+A*x^2+y)= (d*x^2)^2+A*(d*x^2)+B := by grind
theorem ratio (w z x y : R) (a : w*z=x*y) :
    w*x*(w*z+x*y-w*y-x*z)=-(w*z)*(w-x)^2 := by
  have t := congrArg (fun b => w^2*b) a
  have u := congrArg (fun b => w*x*b) a
  dsimp at t u
  grind
#print axioms counts
#print axioms size
#print axioms discriminant
#print axioms dualGap
#print axioms synchronous
#print axioms marked
#print axioms widthIdentity
#print axioms skew
#print axioms torsionPair
#print axioms descent
#print axioms quartic
#print axioms ratio
end Frames
