import Plus.Step68Light
import Plus.Step68Blocks
namespace Band68
open Cut68
set_option maxHeartbeats 1600000
variable {v w : V} {l k m : List V}

def noPositive (l k m : List V) :=
  ∀ x∈l, ∀ y∈k, ∀ z∈m, 0<pair x y → 0<pair y z → 0<pair z x → False
theorem cycle (h : noPositive l k m) : noPositive k m l :=
  fun y v z w x u s t r => h x u y v z w r s t

theorem upperPoint (h : Direction 1 l) :
    ∃ x∈l, 0<x.1 ∧ 0≤x.2 := by
  rcases dichotomy h with a|⟨c,p,k⟩
  · apply Classical.byContradiction;intro n
    have e : tot l Prod.fst≤0 := nonpos (by
      intro y m
      have t : ¬0<y.1 := fun r => n ⟨y,m,r,by rw [a _ m];exact Rat.le_refl⟩
      grind)
    rw [h.hor] at e;grind
  exact ⟨_,k.mem_iff.mpr (show ((1/2:Rat),c)∈_ from List.mem_cons_self),(show (0:Rat)<1/2 by decide +kernel),by dsimp;grind⟩

theorem exclude (a : duo l) (b : duo k) (d : Direction 1 m) (t : noPositive l k m) : False := by
  obtain ⟨x,p,u⟩ := a;obtain ⟨y,q,v⟩ := b;obtain ⟨z,j,g,h⟩ := upperPoint d
  have e := Rat.mul_pos p g
  have f := Rat.mul_pos q g
  apply t _ (u.mem_iff.mpr List.mem_cons_self) _ (v.mem_iff.mpr List.mem_cons_self) _ j
  all_goals unfold pair;dsimp only;grind

theorem exactlyOne (a : Direction 1 l) (b : Direction 1 k) (d : Direction 1 m)
    (t : noPositive l k m) (r : ¬(axis l ∧ axis k ∧ axis m)) :
    (duo l ∧ axis k ∧ axis m) ∨ (axis l ∧ duo k ∧ axis m) ∨ (axis l ∧ axis k ∧ duo m) := by
  have i := dichotomy a;have j := dichotomy b;have z := dichotomy d
  have p := fun x y => exclude (l:=l) (k:=k) x y d t
  have q := fun x y => exclude (l:=k) (k:=m) x y a (cycle t)
  have s := fun x y => exclude (l:=m) (k:=l) x y b (cycle (cycle t))
  grind

theorem complete (a : duo l) (b : Direction 1 k) (g : axis k)
    (z : v∈l) (q : w∈k) : pair v w≠0 := by
  have p : v.2≠0 := by
    obtain ⟨c,i,j⟩ := a
    rw [j.mem_iff] at z
    simp only [List.mem_cons,List.not_mem_nil,or_false] at z
    rcases z with rfl|rfl <;> dsimp only <;> grind
  have k := g w q
  have l := b.active w q
  unfold live at l
  unfold pair
  rw [k,Rat.mul_zero,Rat.zero_add]
  intro e;rcases Rat.mul_eq_zero.mp e with t|t <;> grind

def wedge (v w : V) := v.1*w.2-v.2*w.1
theorem planar (u v w : V) :
    ∃ a b c : Rat, (a≠0 ∨ b≠0 ∨ c≠0) ∧
      a*u.1+b*v.1+c*w.1=0 ∧ a*u.2+b*v.2+c*w.2=0 := by
  by_cases h : wedge v w≠0 ∨ wedge w u≠0 ∨ wedge u v≠0
  · exact ⟨_,_,_,h,by unfold wedge;grind,by unfold wedge;grind⟩
  have z : wedge u v=0 := by grind
  unfold wedge at z
  by_cases x : v.1≠0 ∨ u.1≠0
  · exact ⟨v.1,-u.1,0,by grind,by grind,by grind⟩
  by_cases y : v.2≠0 ∨ u.2≠0
  · exact ⟨v.2,-u.2,0,by grind,by grind,by grind⟩
  exact ⟨1,0,0,by decide,by grind,by grind⟩

theorem boundaryRank {T : Type} (width bases : Atoms68.Row T → Rat) :
    Atoms68.rankTwo (fun x y => width x*bases y+bases x*width y) := by
  intro x y z
  obtain ⟨a,b,c,h,u,v⟩ := planar (width x,bases x) (width y,bases y) (width z,bases z)
  dsimp only at u v
  refine ⟨a,b,c,h,?_⟩
  intro t
  have i := congrArg (fun s => s*bases t) u
  have j := congrArg (fun s => s*width t) v
  dsimp only at i j;grind
end Band68
