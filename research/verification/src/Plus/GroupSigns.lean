import Plus.GroupBlocks
open Std Lean.Grind
namespace Frames39.Grouping
open Minty Slice
set_option maxHeartbeats 1800000
variable {I K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem productSign {x y u v : K} (p : 0<x) (q : 0<v) (a : x*y=u*v) :
    (x-u)*(y-v)≤0 ∧ ((x-u)*(y-v)=0 → x=u ∧ y=v) := by
  have e : x*((x-u)*(y-v))= -v*(x-u)^2 := by grind
  have l := OrderedRing.mul_le_mul_of_nonneg_left (OrderedRing.sq_nonneg (a:=x-u))
    (show 0≤v by grind)
  constructor
  · by_cases t : (x-u)*(y-v)≤0
    · exact t
    have := OrderedRing.mul_lt_mul_of_pos_left (show 0<(x-u)*(y-v) by grind) p
    grind
  intro t
  have z : x=u := by
    by_cases g : x=u
    · exact g
    have := OrderedRing.mul_lt_mul_of_pos_left (OrderedRing.sq_pos (show x-u≠0 by grind)) q
    grind
  subst u
  have k := Field.inv_mul_cancel (show x≠0 by grind)
  have := congrArg (fun r : K => x⁻¹*r) a
  dsimp only at this;grind

def agrees (r : I → I) (x : I → K) := ∀ i j,r i=r j → x i=x j
def products (r : I → I) (x y : I → K) :=
  ∀ i j,r i=r j → i≠j → 0<x i ∧ 0<y j ∧ x i*y i=x j*y j

theorem fixedGap {r : I → I} {x y u v : I → K} (a : products r x y)
    (f : agrees r u) (g : agrees r v) (i j : I) (e : r i=r j) :
    gap (diff x u) (diff y v) i j≤0 ∧
    (gap (diff x u) (diff y v) i j=0 → x i=x j ∧ y i=y j) := by
  by_cases z : i=j
  · subst j;unfold gap;grind
  obtain ⟨p,q,b⟩ := a i j e z
  have eq : gap (diff x u) (diff y v) i j=(x i-x j)*(y i-y j) := by
    simp only [gap,diff,f i j e,g i j e];grind
  rw [eq];exact productSign p q b

theorem fixedTotal {L : List I} {i : I} (h : i∈L) (x y u v : I → K)
    (f : ∀ j∈L,u j=u i) (g : ∀ j∈L,v j=v i)
    (b : u i+v i=mean L (fun j => x j+y j)) :
    total L (diff x u)+total L (diff y v)=0 := by
  have a : total L u=u i*size L := by
    rw [←constSum];unfold total;rw [List.map_congr_left f]
  have c : total L v=v i*size L := by
    rw [←constSum];unfold total;rw [List.map_congr_left g]
  have m := meanIdentity h (fun j => x j+y j)
  rw [totalPlus,←b] at m
  unfold diff;rw [sumDiff,sumDiff,a,c];grind
end Frames39.Grouping
