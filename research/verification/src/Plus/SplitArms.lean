import Plus.SplitBuild
import Plus.SplitPrime
import Plus.MateProjection
open Contact Peel Rect Rect.Slope
namespace Split20
set_option maxHeartbeats 1800000
variable {x y z a w h : Rat} {xs ys : List Box} {n m : Nat}

open Mate20
variable {p : Nat} {u v : Box}

/-- Equality after restoring the physical width. The pair of lengths
is unordered, so it also detects a match after switching directions. -/
def armMatch (p m : Nat) (u v : Box) :=
  samePair (W p m*u.w) u.h (W p m*v.w) v.h

def endPair (p m : Nat) (xs : List Box) :=
  ∃ ys u v,xs=ys++[u,v] ∧ armMatch p m u v

theorem terminalPair (t : LastPair w h xs) (p m : Nat) :
    endPair p m xs ∧ xs.dropLast.Pairwise (fun u v => Slope.shape u≠Slope.shape v) := by
  induction t with
  | base u v a b =>
    refine ⟨⟨[],u,v,rfl,.inl ?_⟩,by simp⟩
    simp only [Slope.shape,Prod.mk.injEq] at a b
    rw [a.1,a.2,b.1,b.2];simp
  | @add e xs a _ ih =>
    obtain ⟨⟨ys,u,v,y,z⟩,f⟩ := ih
    have b : xs≠[] := by simp [y]
    refine ⟨⟨e::ys,u,v,by rw [y];rfl,z⟩,?_⟩
    rw [List.dropLast_cons_of_ne_nil b,List.pairwise_cons]
    exact ⟨fun d h => Ne.symm (a d ((List.dropLast_sublist xs).subset h)),f⟩

theorem orderedMatch (hp : Poly.IsPrime p) (r : p=3*m+2) (s : Square m xs)
    (a : u∈xs) (b : v∈xs) (f : armMatch p m u v) : Slope.shape u=Slope.shape v := by
  have w := armMatches hp r s s a b f
  have y := s.unit _ a
  have z := s.unit _ b
  have j : (m:Rat)*u.w≠0 := by intro h;rw [h] at y;grind
  have h : u.h=v.h := Two20.mulCancel j (by rw [w] at y ⊢;grind)
  simp [Slope.shape,w,h]

theorem oneList (hp : Poly.IsPrime p) (r : p=3*m+2) (s : Square m xs)
    (t : LastPair w h xs) :
    endPair p m xs ∧ xs.dropLast.Pairwise (fun u v => ¬armMatch p m u v) := by
  obtain ⟨a,b⟩ := terminalPair t p m
  refine ⟨a,?_⟩
  have i := (List.dropLast_sublist xs).subset
  exact List.Pairwise.imp_of_mem (fun e d k f => k (orderedMatch hp r s (i e) (i d) f)) b

/-- Two explicit repeated pairs. Keeping one representative of each
leaves exactly 2m-2 pairwise distinct physical shapes across both arms. -/
theorem twoArms (hp : Poly.IsPrime p) (r : p=3*m+2) (l : 3≤m) :
    ∃ xs ys,Square m xs ∧ Square m ys ∧ endPair p m xs ∧ endPair p m ys ∧
    (xs.dropLast++ys.dropLast).length=2*m-2 ∧
    (xs.dropLast++ys.dropLast).Pairwise (fun u v => ¬armMatch p m u v) := by
  obtain ⟨xs,s,t,⟨w,h,z⟩,c⟩ := squares l
  obtain ⟨i,j⟩ := oneList hp r s z
  obtain ⟨a,b⟩ := oneList hp r t z.flip
  refine ⟨_,_,s,t,i,a,?_,List.pairwise_append.mpr ⟨j,b,?_⟩⟩
  · rw [List.length_append,List.length_dropLast,List.length_dropLast,s.size,t.size];omega
  intro u e v d f
  have o := (List.dropLast_sublist _).subset e
  have q := (List.dropLast_sublist _).subset d
  exact c _ o _ q (armMatches hp r s t o q f)

theorem twoArmsP :
    ∃ xs ys,Square 39996585628765 xs ∧ Square 39996585628765 ys ∧
      endPair 119989756886297 39996585628765 xs ∧ endPair 119989756886297 39996585628765 ys ∧
      (xs.dropLast++ys.dropLast).length=79993171257528 ∧
      (xs.dropLast++ys.dropLast).Pairwise (fun u v => ¬armMatch 119989756886297 39996585628765 u v) :=
  twoArms studyPrimes.1 (by decide) (by decide)
end Split20
