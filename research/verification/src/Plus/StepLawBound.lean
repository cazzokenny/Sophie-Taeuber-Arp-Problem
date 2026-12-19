import Plus.StepLawCount
open Poly Gaps05
namespace Curve05
set_option maxHeartbeats 1300000
variable {A B : Rat} {p n : Nat} {i j : Int}

theorem multFour (s : Smooth A B) (P : Point A B) : mult s P 4=dbl (dbl P) := by
  rw [show 4=2+2 from rfl,multSum,show 2=1+1 from rfl,multSum,multOne];rfl

theorem noFour (h : Parameters p i j) (P : Point (left p i) (right p i j))
    (d : dbl (dbl P)=.infinity) : dbl P=.infinity := by
  have a : (group (smooth h)).FiniteOrder P :=
    ⟨4,by decide,(multFour (smooth h) _).trans d⟩
  exact (killedIff h _).mpr ((torsionIff h _).mp a)

theorem distinctClasses (h : Parameters p i j) {P Q : Point (left p i) (right p i j)}
    (a : P ∈ torsionList _ _) (b : Q ∈ torsionList _ _)
    (r : proj (smooth h) P=proj (smooth h) Q) : P=Q := by
  obtain ⟨W,e⟩ := (projEq _).mp r
  have t := kill (smooth h) a
  rw [e,dblAdd (smooth h),kill (smooth h) b,leftId] at t
  rw [e,noFour h _ t,rightId]

theorem fourLower (h : Parameters p i j) (q : Order (ModTwo (smooth h)) n) : 4≤n := by
  have s := smooth h
  have d : ((torsionList _ _).map (proj s)).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp_of_mem
      (fun a b ne e => ne (distinctClasses h a b e)) (distinctRoots s))
  have t := q.lower _ d
  rw [List.length_map] at t
  exact t

theorem quotientBound (h : Parameters p i j) :
    ∃ n, Order (ModTwo (smooth h)) n ∧ 4≤n ∧ n≤size (p%24) i j := by
  obtain ⟨n,f,l⟩ := countCover (listed h)
  rw [blockLength] at l
  exact ⟨n,f,fourLower h f,l⟩

theorem zeroRank (h : Parameters p i j) (e : size (p%24) i j=4) : ¬RankPos p i j :=
  fun q => noGaps h ((fourIff h).mp e) ((rankGaps h).mp q)

theorem exactFour (h : Parameters p i j) (e : size (p%24) i j=4) :
    Order (ModTwo (smooth h)) 4 ∧ ¬RankPos p i j := by
  obtain ⟨n,f,a,b⟩ := quotientBound h
  exact ⟨by rwa [show 4=n by omega],zeroRank h e⟩
#print axioms quotientBound
#print axioms exactFour
end Curve05
