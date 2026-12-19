import Plus.FiveBase
open Poly Junction Peel Few HalfNet
namespace Five
set_option maxHeartbeats 1700000
variable {s x y z : Int} {ps : List Box} {a b c d e : Box}

/-- A three-way cyclic separation forces concurrence. If the three
thresholds miss, one of two open triangular sectors contains a missing cell. -/
theorem converge (h : Part s 5 (hex s) ps)
    (ax : -s<x) (bx : x<s) (ay : -s<y) (by' : y<s) (az : -s<z) (bz : z<s)
    (cover : ∀ p∈ps, (p.b≤x ∧ p.f≤z) ∨ (x≤p.a ∧ p.d≤y) ∨ (y≤p.c ∧ z≤p.e)) : False := by
  have complete : ∀ t, (hex s).has t → ∃ p∈ps,p.has t := by
    intro t k;apply draw;rw [h.cover];unfold Box.ind;rw [if_pos k];decide
  have v : x+y=z := by
    by_cases p : x+y<z
    · obtain ⟨t,T⟩ := Few.cell (a:=x) (b:=s) (c:=y) (d:=s) (e:= -s) (f:=z)
        (by omega) (by omega) (by omega) p (by omega)
      obtain ⟨q,m,w⟩ := complete t (by simp only [Box.has,hex];omega)
      have := cover _ m; unfold Box.has at w;omega
    by_cases q : z<x+y
    · obtain ⟨t,T⟩ := Few.cell (a:= -s) (b:=x) (c:= -s) (d:=y) (e:=z) (f:=s)
        (by omega) (by omega) (by omega) (by omega) q
      obtain ⟨r,m,w⟩ := complete t (by simp only [Box.has,hex];omega)
      have := cover _ m;unfold Box.has at w;omega
    omega
  apply noFull (v:=⟨x,y⟩) h (by decide) (by decide) (by simp only [inside];omega)
  refine ⟨?_,?_,?_⟩
  all_goals
    intro p m
    have := cover p m
    simp only [stopAt,V.z];omega

theorem cut1 (g : Table s a b c d e) (p : R 0 a b) (q : R 0 a c)
    (r : R 0 a d) (t : R 0 a e) : False := by
  have x := g.first.inside;have y := g.second.inside
  have u := g.first.ok;have w := g.second.ok
  simp only [Box.ok,R] at *
  apply noLine (t:=a.b) g.part (by decide) (by decide) .xp (by omega) (by omega)
  simp [lineAt] <;> omega

theorem cut2 (g : Table s a b c d e) (p : R 0 a c) (q : R 0 b c)
    (r : R 0 a d) (t : R 0 b d) (i : R 0 a e) (j : R 0 b e) : False := by
  have x := g.first.inside;have y := g.third.inside
  have u := g.first.ok;have w := g.third.ok
  simp only [Box.ok,R] at *
  apply noLine (t:=max a.b b.b) g.part (by decide) (by decide) .xp (by omega) (by omega)
  simp [lineAt] <;> omega

theorem tri2 (g : Table s a b c d e) (i : R 0 a b) (j : R 1 a c) (k : R 2 b c)
    (l : R 1 a d) (m : R 2 b d) (n : R 1 a e) (o : R 2 b e) : False := by
  have va := g.first.inside;have vb := g.second.inside;have vc := g.third.inside
  have xa := g.first.ok;have xb := g.second.ok;have xc := g.third.ok
  simp only [Box.ok,R] at *
  apply converge (x:=a.b) (y:=b.d) (z:=a.f) g.part (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  simp <;> omega

theorem tri3 (g : Table s a b c d e) (i : R 0 a b) (j : R 0 a c) (k : R 1 a d)
    (l : R 2 b d) (m : R 2 c d) (n : R 1 a e) (o : R 2 b e) (p : R 2 c e) : False := by
  have va := g.first.inside;have vb := g.second.inside;have vd := g.fourth.inside
  have xa := g.first.ok;have xb := g.second.ok;have xd := g.fourth.ok
  simp only [Box.ok,R] at *
  apply converge (x:=a.b) (y:=max b.d c.d) (z:=a.f) g.part (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  simp <;> omega

theorem loop3 (g : Table s a b c d e) (i : R 0 a b) (j : R 3 a c) (k : R 0 b c) : False := by
  have := g.first.ok;have := g.second.ok;have := g.third.ok
  simp only [Box.ok,R] at *;omega

theorem loop4 (g : Table s a b c d e) (i : R 0 a b) (j : R 0 b c) (k : R 3 a d)
    (l : R 0 c d) : False := by
  have := g.first.ok;have := g.second.ok;have := g.third.ok;have := g.fourth.ok
  simp only [Box.ok,R] at *;omega

theorem loop5 (g : Table s a b c d e) (i : R 0 a b) (j : R 0 b c) (k : R 0 c d)
    (l : R 3 a e) (m : R 0 d e) : False := by
  have := g.first.ok;have := g.second.ok;have := g.third.ok;have := g.fourth.ok;have := g.fifth.ok
  simp only [Box.ok,R] at *;omega

end Five
