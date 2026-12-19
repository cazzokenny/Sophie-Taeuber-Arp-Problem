import Plus.StepPanTree3
open Poly Junction Peel Few HalfNet 
namespace Pan04
set_option maxHeartbeats 5000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

variable {t : Int}
theorem halfResult (g : Case s 5 ps) : required s 5 ps := by
  apply Classical.byContradiction;intro b
  obtain ⟨_,_,_,_,_,h⟩ := corners g b
  exact branch1481 h

theorem oneSide (g : Part s (2*5) r qs) (a : 0<s)
    {f : Box → Box} (w : Action f) (e : f r=U s) :
    required s 5 qs := by
  have h := moved w g
  rw [e] at h
  obtain ⟨j,d,p,t,b⟩ := halfResult ⟨a,by decide,rfl,h⟩
  obtain ⟨q,y,rfl⟩ := List.mem_map.mp t
  exact ⟨j,d,q,y,(w.iso q).trans b⟩

theorem bothSides (g : Part s (2*5) (hex s) ps) (a : 0<s)
    (top : ∃ xs, xs.Sublist ps ∧ Part s (2*5) (up s 0) xs)
    (bot : ∃ ys, ys.Sublist ps ∧ Part s (2*5) (HalfNet.down s) ys) : False := by
  obtain ⟨xs,sx,x⟩ := top
  obtain ⟨ys,sy,y⟩ := bot
  obtain ⟨i,ei,p,hp,cp⟩ := oneSide x a (Few.shift s 0)
    (by simp only [move,up,U,Box.mk.injEq];grind)
  obtain ⟨j,ej,q,hq,cq⟩ := oneSide y a (act invertAction (Few.shift s 0))
    (by simp only [move,invert,turn,HalfNet.down,U,Box.mk.injEq];grind)
  have eq : i=j := Int.eq_of_mul_eq_mul_left (show 2*(5:Int)≠0 by omega) (ei.trans ej.symm)
  subst j
  apply noncongruent g (sx.subset hp) (sy.subset hq) _ (cp.trans cq.symm)
  intro e;subst q
  have := coordinates (x.ok _ hp) (subset x hp)
  have := coordinates (y.ok _ hq) (subset y hq)
  have := x.ok _ hp
  simp only [up,HalfNet.down,Box.ok] at *;omega
theorem splitAt (g : Part s 10 (hex s) ps)
    (a : 0≤t) (b : t<s) (h : ∀ p∈ps,t≤p.c ∨ p.d≤t) : False := by
  have side (q : Cell) : (up s t).has q ↔ (hex s).has q ∧ t≤test .yp q := by
    have := q.low;have := q.high
    simp only [up,hex,test,Box.has];omega
  have top := subregion g (q:=up s t) (by simp only [up,Box.ok];omega)
    (fun q f => ((side q).mp f).1) (by
      intro p w v z x y r
      apply (side z).mpr
      refine ⟨subset g w z y,?_⟩
      have := ((side v).mp r).2
      have := h _ w
      simp only [Box.has,test] at *;omega)
  obtain ⟨xs,sx,x⟩ := top

  obtain ⟨rfl,_⟩ := Few.centralLine .yp (by decide : 0<10) (by decide) a b
    ⟨x.valid,_,x.weightOf⟩ side
  apply bothSides g b ⟨xs,sx,x⟩
  apply subregion g
  · simp only [HalfNet.down,Box.ok];omega
  · intro z;simp only [HalfNet.down,hex,Box.has];omega
  intro p w v z x y r
  have := subset g w z y
  have := h _ w
  simp only [hex,Box.has,HalfNet.down] at *;omega
theorem noLine (g : Part s 10 (hex s) ps) (d : Axis)
    (a : -s<t) (b : t<s) (h : ∀ p∈ps,lineAt d t p) : False := by
  have w := moved (turnsOK (angle d)) g
  have j : turns (hex s) (angle d)=hex s := by
    cases d <;> simp [turns,turn,angle,hex]
  rw [j] at w
  have bar : ∀ p∈ps.map (fun p => turns p (angle d)),t≤p.c ∨ p.d≤t := by
    intro p m
    obtain ⟨q,z,rfl⟩ := List.mem_map.mp m
    have := h q z
    cases d <;> simp only [turns,turn,angle,lineAt] at * <;> omega
  by_cases e : 0≤t
  · exact splitAt w e b bar
  have v := moved invertAction w
  rw [show invert (hex s)=hex s by simp [invert,hex,turn]] at v
  apply splitAt v (t:= -t) (by omega) (by omega)
  intro p m
  obtain ⟨q,z,rfl⟩ := List.mem_map.mp m
  have := bar q z
  simp only [invert,turn];omega

theorem noTenChord (g : Dissection s 10 ps) : ¬containsChord s ps := by
  rintro ⟨d,t,a,b,h⟩
  exact noLine (whole g) d a b h

theorem separator (g : Dissection s 10 ps) :
    ¬containsY s ps ∧ ¬containsChord s ps := by
  refine ⟨?_,noTenChord g⟩
  rintro ⟨v,a,h|h⟩
  · exact Ten04.fullImpossible (whole g) a h
  exact Ten04.revImpossible (whole g) a h
#print axioms halfResult
#print axioms noTenChord
#print axioms separator

end Pan04
