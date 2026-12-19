import Plus.Step68Distinct
import Plus.RectPublish
namespace Strips68
open Count68 Rect Rect.Slope
set_option maxHeartbeats 1100000
variable {l : List Box} {w h x y : Rat} {n : Nat}

theorem lastCount (p : LastPair w h l) : card (l.map shape)+1=l.length := by
  induction p with
  | base e d r s =>
    rw [List.map_cons,List.map_cons,List.map_nil,r,s,cons,cons]
    simp [card]
  | @add e xs a _ ih =>
    have u : shape e∉(List.map shape xs) := by
      rw [List.mem_map];rintro ⟨d,m,z⟩;exact a d m z
    rw [List.map_cons,cons,if_neg u,List.length_cons,ih]

theorem orderedSize (p : Built x y n l) (a b : Box) (u : a∈l) (v : b∈l) :
    shape a=shape b ↔ a.w=b.w := by
  have f := (p.good a u).2.2.2.2.2.2
  have g := (p.good b v).2.2.2.2.2.2
  constructor
  · exact fun e => congrArg Prod.fst e
  intro e
  rw [←e] at g
  have t : a.h=b.h := by
    calc
      _ = a.w*a.h*b.h := by rw [show a.w*a.h*b.h=a.w*b.h*a.h by grind,g];grind
      _ = _ := by rw [f];grind
  unfold shape;rw [e,t]

theorem everyOrder (m : 2≤n) (u : 0<x) (v : 0<y) (e : x*y=n) :
    ∃ l, Built x y (n-1) l ∧ card (l.map Box.w)=n-1 := by
  have t : n-1+1=n := by omega
  obtain ⟨l,q⟩ := alternating (n-1) (by omega) u v (by rw [t,e])
  obtain ⟨_,_,p,_,_⟩ := q.pair
  have b := lastCount p
  rw [invariant (f:=shape) (g:=Box.w) (fun a h b k => orderedSize q a b h k),q.len] at b
  exact ⟨l,q,by omega⟩
end Strips68
