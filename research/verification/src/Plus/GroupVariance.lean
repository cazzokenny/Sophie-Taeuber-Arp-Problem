import Plus.SkewResult
open Std Lean.Grind
namespace Frames39.Grouping
open Minty Slice
set_option maxHeartbeats 1800000
variable {I K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def size (L : List I) : K := total L (fun _ => 1)
theorem sizePos {L : List I} {i : I} (m : i∈L) : 0<(size L:K) := by
  have n : ∀ T : List I,0≤(size T:K) := by
    intro T
    induction T with
    | nil => simp [size,total];grind
    | cons i t ih =>
      rw [show (size (i::t):K)=1+size t by simp [size,total]]
      grind
  cases L with
  | nil => simp at m
  | cons j l =>
    rw [show (size (j::l):K)=1+size l by simp [size,total]]
    have := n l;grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem constSum (L : List I) (a : K) : total L (fun _ => a)=a*size L := by
  have h := sumScale L a (fun _ => 1)
  simpa only [size,Semiring.mul_one] using h

def gap (x y : I → K) (i j : I) := (x i-x j)*(y i-y j)
theorem pairs (L : List I) (x y : I → K) :
    total L (fun i => total L (gap x y i)) =
    2*(size L * pairing L x y - total L x*total L y) := by
  have row (i : I) : total L (gap x y i) =
      size L*(x i*y i) - total L y*x i - total L x*y i + pairing L x y := by
    have e : gap x y i=fun j => x i*y i - x i*y j - y i*x j + x j*y j := by
      funext j;unfold gap;grind
    rw [e,totalPlus,sumDiff,sumDiff,constSum L (x i*y i),sumScale,sumScale]
    unfold pairing;grind
  rw [show (fun i => total L (gap x y i))=
    fun i => size L*(x i*y i) - total L y*x i - total L x*y i + pairing L x y from funext row]
  rw [totalPlus,sumDiff,sumDiff,sumScale,sumScale,sumScale,constSum]
  unfold pairing;grind

theorem variance {L : List I} {x y : I → K} (j : I) (m : j∈L)
    (bal : total L x+total L y=0)
    (neg : ∀ i∈L,∀ k∈L,gap x y i k≤0) :
    pairing L x y≤0 ∧ (pairing L x y=0 → ∀ i∈L,∀ k∈L,gap x y i k=0) := by
  have row := fun i h => equality L (gap x y i) (neg i h)
  have a := equality L (fun i => total L (gap x y i)) (fun i h => (row i h).1)
  have e := pairs L x y
  have p := sizePos (K:=K) m
  have sq := OrderedRing.sq_nonneg (a:=total L x)
  obtain ⟨h,k⟩ := a
  have xy : total L x*total L y= -(total L x)^2 := by grind
  rw [xy] at e
  constructor
  · by_cases l : pairing L x y≤0
    · exact l
    have := OrderedRing.mul_lt_mul_of_pos_left (show 0<pairing L x y by grind) p
    grind
  intro r i f
  apply (row i f).2
  rw [r,Semiring.mul_zero] at e
  clear bal xy
  exact k (by grind) i f
#print axioms variance
end Frames39.Grouping
