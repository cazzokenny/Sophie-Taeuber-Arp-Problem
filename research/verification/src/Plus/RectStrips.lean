import Plus.RectNumbers
open Poly Contact Peel
namespace Rect.Census
set_option maxHeartbeats 1000000
variable {ts xs ys zs : List Box} {u v s : Rat} {q : Nat} {P : Box → Prop} {e : Box}

theorem cutFull (p : ts.Perm (e::xs)) (h : P e) : tally ts P=tally xs P+1 := by
  classical
  unfold tally
  rw [(p.filter _).length_eq,List.filter_cons,if_pos (by simpa using h),List.length_cons]

theorem oneMiss {n : Nat} (h : 0<n) : ¬small 2 1 (power n) := by
  have u := misses (by decide : (1:Rat)≠0) h
  rw [Rat.one_mul] at u;exact u
theorem firstRow (h : Notch 139 3 u v ts) (a : exactLevel u 134) :
    ∃ xs, ts.Perm (firstStrip::xs) ∧ ring u v B 1 xs := by
  obtain ⟨z,_⟩ := paired h a (t:=1) (by decide) (by decide)
  rw [show mark 1=138 by decide +kernel] at z
  have b := h.first;have r := h.size
  apply peelX (q:=2) (s:=power 1) (start h) _ (by decide) (by decide) (by grind)
    (oneMiss (n:=1) (by decide)) (by decide +kernel)
  change count 2 0 (power 1) ts+1=ts.length;omega

theorem proj (q : Nat) (xs : List Box) (s : Rat) :
    tally xs (across q s)=count q 0 s (xs.map Box.flip) := by
  simp [across,tally,count,kept,List.filter_map,Function.comp_def]
theorem secondRow (h : Notch 139 3 u v ts) (g : ratio G 1 v)
    (p : ts.Perm (firstStrip::xs)) (r : ring u v B 1 xs) :
    ∃ ys, xs.Perm (secondStrip::ys) ∧ ring u v B D ys := by
  have z := first auxPrime (upRule auxPrime h.flip) (v137 g) (improper auxPrime) (by decide +kernel)
  have l := p.length_eq;rw [List.length_cons] at l
  have n := h.size;have b := h.second
  have k : ¬across 137 137 firstStrip :=
    fun u => improper auxPrime ((membership 137 137 1).mp u.2)
  have d : tally ts (across 137 137)=tally xs (across 137 137) := remove p k
  rw [List.length_map] at z
  rw [show tally ts (across 137 137)=count 137 0 137 (ts.map Box.flip) from proj 137 ts 137] at d
  apply peelY (q:=137) (s:=137) r _ (by decide +kernel) (by decide) (by grind)
    (improper auxPrime) (by decide +kernel)
  omega

theorem thirdRow (h : Notch 139 3 u v ts) (a : exactLevel u 134)
    (p : ts.Perm (firstStrip::xs)) (r : xs.Perm (secondStrip::ys)) (j : ring u v B D ys) :
    ∃ zs, ys.Perm (thirdStrip::zs) ∧ ring u v J D zs := by
  have f : ¬small 2 B (power 2) := bLevel.2
  have b := (axes h a).1.fits (t:=2) (by decide)
  rw [Rat.one_mul] at b
  have m : B≠u := by intro e;rw [e] at f;exact f b
  have e1 : ¬full 2 0 (power 2) firstStrip := fun u =>
    oneMiss (by decide : 0<2) ((membership _ _ _).mp u.2)
  have e2 : ¬full 2 0 (power 2) secondStrip := fun u => f ((membership _ _ _).mp u.2)
  have e := (remove p e1).trans (remove r e2)
  have l := p.length_eq;have k := r.length_eq;rw [List.length_cons] at l k
  have n := h.size
  have z := (paired h a (t:=2) (by decide) (by decide)).1
  rw [show mark 2=136 by decide +kernel] at z
  change tally ts (full 2 0 (power 2))=_ at z
  apply peelX (q:=2) (s:=power 2) j _ (by decide +kernel) (by decide +kernel) m f
    (by decide +kernel)
  omega

theorem fourthRow (h : Notch 139 3 u v ts) (a : exactLevel u 134)
    (p : ts.Perm (firstStrip::xs)) (r : xs.Perm (secondStrip::ys))
    (j : ys.Perm (thirdStrip::zs)) (k : ring u v J D zs) :
    ∃ ds, zs.Perm (inner u v::ds) := by
  have g := (axes h a).2
  have f := g.fits (t:=1) (by decide)
  have e := tLevel g
  have m := misses g.right (t:=1) (by decide)
  have i : D≠v := by intro i;apply m;rw [←i] at e ⊢;exact e
  have l : inside 2 0 (v*power 1) D := (membership _ _ _).mpr e
  have w : inside 2 0 (v*power 1) 1 := (membership _ _ _).mpr f
  have e1 := cutFull (P:=across 2 (v*power 1)) p ⟨inside.center _ _ _,w⟩
  have e2 := cutFull (P:=across 2 (v*power 1)) r ⟨l,w⟩
  have e3 := cutFull (P:=across 2 (v*power 1)) j ⟨inside.center _ _ _,l⟩
  have s := (paired h a (t:=134) (by decide) (by decide)).2.1
  rw [show mark 134=4 by decide +kernel,show 135-134=1 by decide,←proj] at s
  have m1 := p.length_eq;have m2 := r.length_eq;have m3 := j.length_eq
  rw [List.length_cons] at m1 m2 m3
  have n := h.size
  exact insideStrip k (by omega) h.first.1 h.second.1 i m (by simpa using h.ratio)

theorem positions (h : Notch 139 3 u v ts) (a : exactLevel u 134) (b : ratio G 1 v) :
    ∃ ds, ts.Perm (firstStrip::secondStrip::thirdStrip::inner u v::ds) := by
  obtain ⟨xs,p,r⟩ := firstRow h a
  obtain ⟨ys,t,g⟩ := secondRow h b p r
  obtain ⟨zs,s,j⟩ := thirdRow h a p t g
  obtain ⟨ds,m⟩ := fourthRow h a p t s j
  exact ⟨ds,p.trans (.cons _ (t.trans (.cons _ (s.trans (.cons _ m)))))⟩
#print axioms positions
end Rect.Census
