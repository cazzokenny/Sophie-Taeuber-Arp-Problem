import Plus.NetTriple
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}

variable {s a b e f : Int} {k : Nat} {ps : List Box} {F : Gates} {x y z : V} {i j : D}

open Trident
theorem clipPair (x : Rat) : (max x 0)^2+(max (-x) 0)^2=x^2 := by
  by_cases h : x≤0
  · rw [show max x 0=0 by grind,show max (-x) 0= -x by grind];grind
  rw [show max x 0=x by grind,show max (-x) 0=0 by grind];grind

theorem fourFees (x y z : Rat) :
    tip x y + tip (-z) (-y) + Trident.mid (-z) (-y) (-x) + Trident.mid x y z=6 := by
  unfold Trident.tip Trident.mid
  rw [show -z+ -y= -(y+z) by grind,show -y+ -x= -(x+y) by grind,
    show - -z=z by grind,show - -(x+y)=x+y by grind]
  have u := clipPair x;have v := clipPair z;grind
theorem roofForm (x y z : Rat) :
    tip x y=Fork.tip (1-y) (1+x) ∧ tip (-z) (-y)=Fork.tip (1-y) (1-y-z) ∧
    Trident.mid (-z) (-y) (-x)=Fork.roof (1-y) (1+x) (1-y-z) := by
  unfold Trident.tip Trident.mid Fork.tip Fork.roof
  rw [show 1+x-(1-y)=x+y by grind,show 1+x-1=x by grind,
    show 1-y-z-(1-y)= -z by grind,show 1-y-z-1= -z+ -y by grind,
    show - -z=z by grind,show -(-y+ -x)=x+y by grind]
  have := clipPair z
  exact ⟨by grind,by grind,by grind⟩

theorem parallelAdmits {x y z : Rat} (l : Trident.inside x y) (r : Trident.inside z y)
    (w : x<z) (h : 0≤y)
    (left : properFee k (tip x y)) (low : properFee k (Trident.mid x y z))
    (right : properFee k (tip (-z) (-y))) (top : properFee k (Trident.mid (-z) (-y) (-x))) :
    Fork.Admits k := by
  obtain ⟨i,u,_,d⟩ := left;obtain ⟨j,v,_,e⟩ := right
  obtain ⟨m,t,_,o⟩ := top;obtain ⟨n,a,_,f⟩ := low
  have q := congrArg (fun t : Rat => k*t) (fourFees x y z)
  dsimp only at q
  have jn : i+j+m+n=k := by
    apply Rat.natCast_inj.mp
    simp only [Rat.natCast_add];grind
  obtain ⟨f1,f2,f3⟩ := roofForm x y z
  rw [f1] at d;rw [f2] at e;rw [f3] at o
  unfold Trident.inside at l r
  by_cases b : 1-y-z≤1+x
  · exact ⟨1-y,1+x,1-y-z,by constructor <;> grind,i,j,m,u,v,t,by omega,d,e,o⟩
  exact ⟨1-y,1-y-z,1+x,by constructor <;> grind,j,i,m,v,u,t,by omega,e,d,
    by unfold Fork.roof at *;grind⟩

end Net45
