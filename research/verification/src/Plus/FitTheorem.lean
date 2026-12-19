import Plus.FitFamily
open Contact hiding side
open Rect
namespace Fit20
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {p m n : Nat} {d s k i j a b : Int} {e v : Box} {xs ys zs : List Box}
  {q C D : Poly.Box} {ps : List Poly.Box} {X Y x y h w : Rat}
open Split20 Poly.Edge
variable {g : I} {top : Bool} {idx : choices m}

/-- The indexing type has size N. We require one common lattice scale
and separate orbits for the full dihedral action with permutations. -/
def Many (s : Int) (p N : Nat) (extra : List Poly.Box → Prop) :=
  ∃ F : Fin N → List Poly.Box,
    (∀ i,EqualGrid s p (F i) ∧ Equality p s (F i) ∧ extra (F i)) ∧
    ∀ i j,Poly.SameLayout (F i) (F j) → i=j

theorem doubleFamilies (hp : Poly.IsPrime p) (hq : Poly.IsPrime (p+2)) (lp : 11≤p)
    (r : p=3*m+2) (l : 3≤m) (o : m%2=1) :
    Peel.eventually (fun d => Many (p*d) p ((m-1)/2) (Twice p)) := by
  obtain ⟨xs,ys,u,v,i,j,_,t⟩ := twoArms hp r l
  apply (latticeFamilies hp hq lp r l o u v).imp
  rintro d _ ⟨F,h,g⟩
  exact ⟨F,fun i1 => ⟨(h i1).1,(h i1).2.1,(h i1).2.2.1 ⟨i,j,t⟩⟩,g⟩

theorem perfectFamilies (hp : Poly.IsPrime p) (hq : Poly.IsPrime (p+2)) (lp : 11≤p)
    (r : p=3*m+2) (l : 3≤m) (o : m%2=1) :
    Peel.eventually (fun d => Join20.Squares m → Many (p*d) p ((m-1)/2) (Poly.Dissection (p*d) p)) := by
  by_cases k : Join20.Squares m
  · obtain ⟨xs,ys,u,v,t⟩ := k
    apply (latticeFamilies hp hq lp r l o u v).imp
    rintro d _ ⟨F,h,g⟩ _
    exact ⟨F,fun i => ⟨(h i).1,(h i).2.1,(h i).2.2.2 t⟩,g⟩
  exact ⟨1,by decide,fun _ _ h => False.elim (k h)⟩

def Count (p N : Nat) :=
  ∃ s : Int,0<s ∧ Many s p N (Twice p) ∧
    (Join20.Squares (p/3) → Many s p N (Poly.Dissection s p))

/-- Study 20, Theorem D. Both families admit the same outer side.
The existence of the perfect family remains conditional on the two
rational square tilings with distinct widths. -/
theorem theoremD (hp : Poly.IsPrime p) (hq : Poly.IsPrime (p+2)) (lp : 11≤p) :
    Count p ((p/3-1)/2) := by
  obtain ⟨l,r,o⟩ := Split20.size hp hq lp
  obtain ⟨d,w,i,j⟩ := ((doubleFamilies hp hq lp r l o).both (perfectFamilies hp hq lp r l o)).some
  exact ⟨_,Int.mul_pos (by omega : 0<(p:Int)) w,i,j⟩

theorem theoremDP : Count 119989756886297 19998292814382 :=
  theoremD studyPrimes.1 studyPrimes.2.1 (by decide)
end Fit20
