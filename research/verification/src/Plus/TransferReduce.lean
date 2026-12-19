import Plus.TransferSqueeze
open Contact hiding side cost
open Rect Two20
namespace Transfer19
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {p m n j : Nat} {x y z a b h w : Rat}
  {xs ys zs us vs : List Box} {e v : Box}


theorem compress (g : Template (n+1) (e::xs)) (h : e.w=1) :
    ∃ ys,Template n ys := by
  have l : 2≤n := by have := g.square.lower;omega
  let a := ((n+1:Nat):Rat)/(n:Rat)
  have p := Rat.natCast_pos.mpr (show 0<n by omega)
  have b : 0<a := by
    unfold a;rw [Rat.div_def];exact Rat.mul_pos (Rat.natCast_pos.mpr (by omega)) (Rat.inv_pos.mpr p)
  have v : a*n=((n+1:Nat):Rat) := Rat.div_mul_cancel (by grind)
  have o := g.ok e (by simp)
  have z : (1-e.h)*a=1 := by
    have d := g.area e (by simp);rw [h,Rat.mul_one] at d
    apply Peel.canc p
    rw [Rat.mul_assoc,v]
    rw [Rat.natCast_add,show ((1:Nat):Rat)=1 by decide] at d ⊢;grind
  have f (t : Box) (i : t∈xs) :=
    squeezeTile o (g.ok t (by simp [i])) b z (apart g h i)
  refine ⟨xs.map (shift e a),l,by have := g.size;simp at this;rw [List.length_map,this],?_,?_,?_,?_⟩
  · intro t i
    obtain ⟨q,r,rfl⟩ := List.mem_map.mp i;exact (f _ r).1
  · intro t i
    obtain ⟨q,r,rfl⟩ := List.mem_map.mp i
    rw [(f _ r).2,show (shift e a q).w=q.w by rfl]
    calc
      _ = a*n*q.w*q.h := by grind
      _ = _ := by rw [v];exact g.area _ (by simp [r])
  · intro F G
    have w := g.fill F (fun y => G (squeeze e a y))
    obtain ⟨j,k,t⟩ := boundary o z
    rw [cons,weight] at w
    rw [j,k,t] at w
    have eq : total (xs.map (shift e a)) (weight F G)=
        total xs (weight F (fun y => G (squeeze e a y))) := by
      simp only [total,List.map_map];rfl
    rw [eq];grind
  rw [Different,List.pairwise_map];exact (List.pairwise_cons.mp g.diff).2

theorem removeFull (g : Template n xs) (i : e∈xs) (h : e.w=1) :
    ∃ ys,Template (n-1) ys := by
  have v := g.perm (List.perm_cons_erase i)
  cases n with
  | zero => have := g.lower;omega
  | succ n => exact compress v h

theorem smaller (g : Template n xs) (v : ¬Narrow xs) :
    ∃ ys,Template (n-1) ys := by
  apply Classical.byContradiction;intro z
  apply v
  intro e i
  have a := g.ok e i
  have w : e.w≠1 := fun h => z (removeFull g i h)
  have h : e.h≠1 := fun t => z (removeFull g.flip (List.mem_map_of_mem i) t)
  simp only [Box.w,Box.h,Box.ok] at a w h ⊢;grind

theorem transfer (hp : Large p) (u : Template n xs) (l : n≤p) (h : p<m) (t : m<2*p) :
    Join20.Squares m := by
  induction n using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    by_cases w : Narrow xs
    · exact fromNarrow hp u.square u.diff w l h t
    obtain ⟨ys,z⟩ := smaller u w
    exact ih (n-1) (by have := u.lower;omega) z (by omega)

end Transfer19
