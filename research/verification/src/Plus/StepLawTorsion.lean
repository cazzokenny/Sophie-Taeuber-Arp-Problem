import Plus.StepLawFree
open Poly Peel Gaps05
namespace Curve05
set_option maxHeartbeats 1300000
variable {A B : Rat} {p : Nat} {i j : Int}

def torsionList (A B : Rat) : List (Point A B) :=
  [.infinity, .affine 0 0 (by unfold On;grind), .affine (-A) 0 (by unfold On;grind),
    .affine (-B) 0 (by unfold On;grind)]

theorem distinctRoots (s : Smooth A B) : (torsionList A B).Nodup := by
  obtain ⟨a,b,c⟩ := s
  simp only [torsionList,List.nodup_cons,List.mem_cons,List.not_mem_nil,
    List.nodup_nil,Point.affine.injEq]
  grind

def dbl (P : Point A B) := plus P P

theorem dblX (s : Smooth A B) (P : Point A B) :
    xread (dbl P)=twice A B (xread P) := (group s).readDouble P

theorem orderTwo (s : Smooth A B) (P : Point A B) (d : dbl P=.infinity) :
    (group s).FiniteOrder P := by
  refine ⟨2,by decide,?_⟩
  change plus (plus .infinity P) P=_
  rw [leftId];exact d

theorem kill (s : Smooth A B) {P : Point A B} (h : P∈torsionList A B) :
    dbl P=.infinity := by
  simp only [torsionList,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · rfl
  · exact (group s).vertical 0 (by unfold On;grind)
  · exact (group s).vertical (-A) (by unfold On;grind)
  · exact (group s).vertical (-B) (by unfold On;grind)

theorem torsionIff (h : Parameters p i j) (P : Point (left p i) (right p i j)) :
    (group (smooth h)).FiniteOrder P ↔ P∈torsionList _ _ := by
  constructor
  · intro a
    rcases (fourPoints h _ _).mp a with rfl|⟨X,f,t,rfl⟩
    · exact List.mem_cons_self
    rcases t with rfl|rfl|rfl <;> simp [torsionList]
  exact fun k => orderTwo (smooth h) P (kill (smooth h) k)

theorem killedIff (h : Parameters p i j) (P : Point (left p i) (right p i j)) :
    dbl P=.infinity ↔ P∈torsionList _ _ :=
  ⟨fun u => (torsionIff h _).mp (orderTwo (smooth h) P u),kill (smooth h)⟩

theorem fullTorsion (h : Parameters p i j) :
    let L := torsionList (left p i) (right p i j)
    L.length=4 ∧ L.Nodup ∧ ∀ P,
      ((group (smooth h)).FiniteOrder P ↔ P∈L) ∧ (P∈L ↔ dbl P=.infinity) :=
  ⟨rfl,distinctRoots (smooth h),fun P => ⟨torsionIff h P,(killedIff h P).symm⟩⟩
#print axioms fullTorsion
end Curve05
