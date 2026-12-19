import Plus.StepPanel
open Poly Peel
namespace Guill05
set_option maxHeartbeats 1400000
variable {p i j : Nat} {x y z : Rat}

structure Recipe (p i j : Nat) (x y z : Rat) : Prop where
  first : 0<x
  rise : x<y
  top : y<z
  low : p*(y^2-x^2)=6*(i:Rat)
  high : p*(z^2-y^2)=6*(j:Rat)
  small : p*(z-x)^2<6
  diff : z-y≠y-x

theorem build (lp : 11≤p) (il : 1≤i) (ir : i≤2) (jl : 1≤j) (jr : j≤2)
    (e : Recipe p i j x y z) :
    Realizes p (1+i+j) (z-x) (x+last p (z-x)) := by
  let u := z-y
  let v := y-x
  let h := z-x
  have q := e.first;have s := e.rise;have t := e.top
  have a : 0<u := by unfold u;grind
  have b : 0<v := by unfold v;grind
  have eq : u+v=h := by unfold u v h;grind
  have l : 0<h := by grind
  obtain ⟨r,k⟩ := lastLaw lp l e.small
  obtain ⟨su,sv,uv⟩ := span a b lp (by rw [eq];exact e.small)
  obtain ⟨pl,pu⟩ := barLaw lp a
  obtain ⟨ql,pv⟩ := barLaw lp b
  have c := panelCut jl jr a (show u<z by unfold u;grind)
    (by rw [←e.high];unfold u;grind) pl pu su
  have d := panelCut il ir b (show v<z-u by unfold u v;grind)
    (by rw [←e.low];unfold u v;grind) ql pv sv
  have g := Cut.bases c d
  rw [eq] at g
  refine ⟨_,Cut.diag (w:=h) (h:=x+last p h) (.inl ⟨rfl,by unfold h;grind⟩) g
    (.trap l r k),?_,?_⟩
  · exact panels j i e.diff (by grind) (by grind) (distinctBoxes e.diff uv pu)
  simp only [List.length_append,List.length_cons,List.length_nil,panelLength il ir,panelLength jl jr]
  omega

theorem construct (lp : 11≤p) (il : 1≤i) (ir : i≤2) (jl : 1≤j) (jr : j≤2)
    (e : Recipe p i j x y z) : Has p (1+i+j) :=
  ⟨by omega,_,_,build lp il ir jl jr e⟩

theorem constructIn (lp : 11≤p) (il : 1≤i) (ir : i≤2) (jl : 1≤j) (jr : j≤2)
    (e : Recipe p i j x y z) (fit : z-x+(x+last p (z-x))≤2) : Fits p (1+i+j) :=
  ⟨by omega,_,_,build lp il ir jl jr e,fit⟩
end Guill05
