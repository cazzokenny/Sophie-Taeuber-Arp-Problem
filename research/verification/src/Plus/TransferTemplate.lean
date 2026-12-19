import Plus.TransferLift
open Contact hiding side cost
open Rect Two20
namespace Transfer19
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {p m n j : Nat} {x y z a b h w : Rat}
  {xs ys zs us vs : List Box} {e v : Box}


/-- The input permits two rectangles. The stronger lower bound needed
by Rect.Square follows from width distinctness. -/
structure Template (n : Nat) (xs : List Box) : Prop where
  lower : 2≤n
  size : xs.length=n
  ok : valid xs
  area : equal n xs
  fill : Fit20.cover xs 1 1
  diff : Different xs

theorem Template.perm (u : Template n xs) (z : xs.Perm ys) : Template n ys := by
  refine ⟨u.lower,z.length_eq.symm.trans u.size,fun d v => u.ok d (z.mem_iff.mpr v),
    fun d v => u.area d (z.mem_iff.mpr v),?_,diffPerm z u.diff⟩
  intro f g
  rw [←u.fill f g]
  clear u
  induction z with
  | nil => rfl
  | cons d _ ih => rw [cons,cons,ih]
  | swap => simp only [cons];grind
  | trans _ _ ih jh => exact jh.trans ih

theorem equalByHeight (l : 0<n) (h : (n:Rat)*e.w*e.h=1) (j : (n:Rat)*v.w*v.h=1)
    (q : e.ok) (w : e.h=v.h) : e.w=v.w := by
  have a : 0<e.h := by unfold Box.ok at q;unfold Box.h;grind
  have k := Rat.mul_pos (Rat.natCast_pos.mpr l) a
  apply Two20.mulCancel (k:=(n:Rat)*e.h) (by grind)
  rw [←w] at j;grind

theorem Template.flip (u : Template n xs) : Template n (xs.map Box.flip) := by
  refine ⟨u.lower,by rw [List.length_map,u.size],flipValid u.ok,flipEqual u.area,
    Split20.flipped u.fill,?_⟩
  rw [Different,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ u.diff
  intro e d j k v g
  exact v (equalByHeight (by have := u.lower;omega) (u.area _ j) (u.area _ k) (u.ok e j) g)

theorem thinPair (u : Template n [e,v]) (j : e.w<1) : e.h≤v.h := by
  have a := u.ok e (by simp);have b := u.ok v (by simp)
  have stepEq (y : Rat) (l : e.b≤y) (r : y<e.t) : v.b≤y ∧ y<v.t := by
    have g := u.fill id (step y)
    simp only [Box.ok,Box.w,cons,nil,weight,id,step] at a b g j
    rw [if_neg (by grind : ¬e.t≤y),if_pos l,if_neg (by grind : ¬(1:Rat)≤y),
      if_pos (by grind : (0:Rat)≤y)] at g
    by_cases h : v.t≤y
    · rw [if_pos h,if_pos (by grind : v.b≤y)] at g;grind
    by_cases f : v.b≤y
    · exact ⟨f,by grind⟩
    rw [if_neg h,if_neg f] at g;grind
  have i := stepEq e.b (by grind) a.2.2.2.2.1
  have r : e.t≤v.t := by
    by_cases h : v.t<e.t
    · have := stepEq v.t (by grind) h;grind
    grind
  unfold Box.h;grind

theorem impossible (u : Template n [e,v]) (l : e.w<v.w) : False := by
  have a := u.ok e (by simp);have b := u.ok v (by simp)
  have z := u.area e (by simp);have t := u.area v (by simp)
  have i := thinPair u (by unfold Box.w at *;unfold Box.ok at b;grind)
  have p := Rat.natCast_pos.mpr (show 0<n by have := u.lower;omega)
  have r := Rat.mul_lt_mul_of_pos_left l p
  have j := Rat.mul_lt_mul_of_pos_right r (show 0<e.h by unfold Box.ok at a;unfold Box.h;grind)
  have k := Rat.mul_le_mul_of_nonneg_left i (show 0≤(n:Rat)*v.w by
    have := Rat.mul_pos p (show 0<v.w by unfold Box.ok at b;unfold Box.w;grind);grind)
  grind

theorem Template.square (u : Template n xs) : Square n xs := by
  refine ⟨?_,u.size,u.ok,u.area,fun i j => by unfold mass;rw [u.fill];grind⟩
  have a := u.lower;have b := u.size
  by_cases i : 3≤n
  · exact i
  have pair : ∃ e v,xs=[e,v] := by
    match xs with
    | [] | [_] | _::_::_::_ => simp at b;omega
    | [e,v] => exact ⟨e,v,rfl⟩
  obtain ⟨e,v,rfl⟩ := pair
  have z := u.diff
  simp [Different] at z
  by_cases h : e.w<v.w
  · exact False.elim (impossible u h)
  exact False.elim (impossible (u.perm (List.Perm.swap _ _ _)) (by grind))

end Transfer19
