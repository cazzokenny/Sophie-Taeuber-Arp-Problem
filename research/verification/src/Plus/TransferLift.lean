import Plus.TransferStrip
open Contact hiding side cost
open Rect Two20
namespace Transfer19
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {p m n j : Nat} {x y z a b h w : Rat}
  {xs ys zs us vs : List Box} {e v : Box}


theorem extend (hp : Large p) (u : Square n xs) (d : Different xs) (w : Narrow xs)
    (l : n≤p) (a1 : Regular p a) {j : Nat} {x y : Rat}
    (q : n≤j) (h : j<2*p) (i : Phase p j x y) (b : Split20.State a x y j) :
    ∃ us vs, Two a x y j us vs := by
  have z := u.lower
  by_cases v : n=j
  · subst j;exact ⟨_,_,insert hp u d w l i b⟩
  cases j with
  | zero => omega
  | succ j =>
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨r,r0,g,c,t⟩ := b.next
      have next := phaseNext hp (j:=j+1) (by omega) (by omega) b.area b.pos r0 a1 i t.product
      obtain ⟨us,vs,f⟩ := extend hp u d w l a1 (j:=j+1) (by omega) (by omega) next t
      exact ⟨_,_,insertStrip f b t g c⟩
termination_by j
decreasing_by omega

theorem finish (l : 3≤m) (v : Patch (m:Rat)⁻¹ 1 1 b m xs) : Square m xs := by
  refine ⟨l,v.size,fun e n => (v.fit e n).1,?_,?_⟩
  · intro e n
    rw [Rat.mul_assoc,(v.fit e n).2.1,Rat.mul_inv_cancel _ (by
      have := Rat.natCast_pos.mpr (show 0<m by omega);grind)]
  intro x y;unfold mass;rw [v.fill];grind

theorem fromNarrow (hp : Large p) (u : Square n xs) (d : Different xs) (w : Narrow xs)
    (l : n≤p) (h : p<m) (t : m<2*p) : Join20.Squares m := by
  have a := hp.lower
  have m0 := Rat.natCast_pos.mpr (show 0<m by omega)
  have p1 := Rat.inv_pos.mpr m0
  have b : Split20.State (m:Rat)⁻¹ 1 1 m :=
    ⟨p1,by decide,by decide,by grind,by rw [Rat.mul_inv_cancel _ (by grind)];grind⟩
  have y := nearby hp (j:=m) (by omega) t (by omega)
  have q : Regular p (m:Rat)⁻¹ := ⟨y.2,by rw [Rat.inv_inv];exact y.1⟩
  have one : Regular p 1 := ⟨regularOne,regularOne.change (by
    have := Rat.mul_inv_cancel (1:Rat) (by decide);grind)⟩
  obtain ⟨us,vs,A,B,v⟩ := extend hp u d w l q (j:=m) (by omega) t (.inl ⟨h,one,one⟩) b
  exact ⟨us,vs,finish (by omega) A,finish (by omega) B,v⟩

end Transfer19
