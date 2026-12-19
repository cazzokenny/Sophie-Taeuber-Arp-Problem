import Std
namespace Accounting
open Std Lean.Grind
variable {R : Type} [CommRing R]
theorem cornerSum (x y z : R) :
  2*x*y+y^2+ (2*y*z+z^2)+(2*z*x+x^2)=(x+y+z)^2 := by grind
theorem squareCross (u v t d x : R) (h : u-v=t*d) (k : u+v=x) :
    u^2-v^2=t*d*x := by grind
theorem threeHeights (a b c : R) :
    (b-a)*(c-a)*(c-b)= a^2*c-a^2*b+a*b^2-a*c^2+b*c^2-b^2*c := by grind
theorem outside (o m n b : Int) (e : o+m+n+b=289776)
    (w : 2*o≥m) (q : 100000*(m+o)+35997*(2*o-m) ≤ 14291546300) :
    m+o ≤ 142914 ∧ n+b≥146862 := by
  have t : m+o ≤ 142915 := by omega
  by_cases t1 : m+o = 142915
  · have k : 2*o-m ≥ 2 := by omega
    omega
  · omega
theorem sectorData :
   [254744,289779,716677,833152,1198076,1575863,1657303,1692338].all
    (fun k : Nat => decide (24*k^2 < 119989756886297)) = true := by decide +kernel
theorem intervals (w h u v s : R)
    (a : 11815*w=4032*s) (b : 1344*h=1105*s)
    (c : 139*u=18*s) (d : 834*v=85*s) :
    (11815*1344: R)*(w*h)=(4032*1105: R)*s^2 ∧
    (11815*139*834: R)*((w-u)*v)=((4032*139-18*11815)*85: R)*s^2 ∧
    (139*139*834: R)*(2*u*v+u^2)=((2*18*85*139+18*18*834): R)*s^2 := by
  have e1 : (11815*w)*(1344*h)=(4032*s)*(1105*s) := by rw [a,b]
  have e2 : (11815*w)*(834*v)=(4032*s)*(85*s) := by rw [a,d]
  have e3 : (139*u)*(834*v)=(18*s)*(85*s) := by rw [c,d]
  have e4 : (139*u)*(139*u)=(18*s)*(18*s) := by rw [c]
  refine ⟨?_,?_,?_⟩
  · calc
      _ = (11815*w)*(1344*h) := by grind
      _ = _ := e1
      _ = _ := by grind
  · calc
      _ = 139*((11815*w)*(834*v))-11815*((139*u)*(834*v)) := by grind
      _ = _ := by rw [e2,e3]; grind
  · calc
      _ = 2*139*((139*u)*(834*v))+834*((139*u)*(139*u)) := by grind
      _ = _ := by rw [e3,e4]; grind
theorem guard : 4032*1105*139=39*11815*1344 ∧
    (4032*139-18*11815)*85 = 3*11815*834 ∧
    (2*18*85*139+18*18*834) = 6*139*834 ∧
    (18*834+85*139)*1344<1105*139*834 := by decide +kernel
theorem charge (g r f d q : Int) (u : 2*g≤r-2) (v : 3*g≤r-2+f) (a : q-g≤d) :
    q-min ((r-2)/2) ((r-2+f)/3) ≤ d := by omega
#print axioms cornerSum
#print axioms squareCross
#print axioms threeHeights
#print axioms outside
#print axioms sectorData
#print axioms intervals
#print axioms guard
#print axioms charge
end Accounting
