import Plus.SixBase
open Poly Junction Peel Few HalfNet
namespace SixTiles
set_option maxHeartbeats 1700000
variable {s x y z : Int} {ps : List Box} {a b c d e f : Box}

/-- A three-way cyclic separation forces concurrence. If the three
thresholds miss, one of two open triangular sectors contains a missing cell. -/
theorem converge (h : Part s 6 (hex s) ps)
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

theorem loop3 (g : Table s a b c d e f) (h0 : R 0 a b) (h1 : R 3 a c) (h2 : R 0 b c) : False := by
  have o0 := g.first.ok
  have o1 := g.second.ok
  have o2 := g.third.ok
  simp only [Box.ok,R] at *;omega

theorem loop4 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 3 a d) (h5 : R 0 c d) : False := by
  have o0 := g.first.ok
  have o1 := g.second.ok
  have o2 := g.third.ok
  have o3 := g.fourth.ok
  simp only [Box.ok,R] at *;omega

theorem loop5 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h6 : R 3 a e) (h9 : R 0 d e) : False := by
  have o0 := g.first.ok
  have o1 := g.second.ok
  have o2 := g.third.ok
  have o3 := g.fourth.ok
  have o4 := g.fifth.ok
  simp only [Box.ok,R] at *;omega

theorem loop6 (g : Table s a b c d e f) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h9 : R 0 d e) (h10 : R 3 a f) (h14 : R 0 e f) : False := by
  have o0 := g.first.ok
  have o1 := g.second.ok
  have o2 := g.third.ok
  have o3 := g.fourth.ok
  have o4 := g.fifth.ok
  have o5 := g.sixth.ok
  simp only [Box.ok,R] at *;omega

theorem cut1 (g : Table s a b c d e f) (h0 : R 0 a b) (h1 : R 0 a c) (h3 : R 0 a d) (h6 : R 0 a e) (h10 : R 0 a f) : False := by
  have w0 := g.first.inside;have w1 := g.second.inside
  have u := g.first.ok;have z := g.second.ok
  simp only [Box.ok,R] at *
  apply noLine (t:=a.b) g.part (by decide) (by decide) .xp (by omega) (by omega)
  simp [lineAt] <;> omega

theorem cut2 (g : Table s a b c d e f) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h6 : R 0 a e) (h7 : R 0 b e) (h10 : R 0 a f) (h11 : R 0 b f) : False := by
  have w0 := g.first.inside;have w1 := g.third.inside
  have u := g.first.ok;have z := g.third.ok
  simp only [Box.ok,R] at *
  apply noLine (t:=(max a.b b.b)) g.part (by decide) (by decide) .xp (by omega) (by omega)
  simp [lineAt] <;> omega

theorem cut3 (g : Table s a b c d e f) (h3 : R 0 a d) (h4 : R 0 b d) (h5 : R 0 c d) (h6 : R 0 a e) (h7 : R 0 b e) (h8 : R 0 c e) (h10 : R 0 a f) (h11 : R 0 b f) (h12 : R 0 c f) : False := by
  have w0 := g.first.inside;have w1 := g.fourth.inside
  have u := g.first.ok;have z := g.fourth.ok
  simp only [Box.ok,R] at *
  apply noLine (t:=(max (max a.b b.b) c.b)) g.part (by decide) (by decide) .xp (by omega) (by omega)
  simp [lineAt] <;> omega

theorem tri2 (g : Table s a b c d e f) (h0 : R 0 a b) (h1 : R 1 a c) (h2 : R 2 b c) (h3 : R 1 a d) (h4 : R 2 b d) (h6 : R 1 a e) (h7 : R 2 b e) (h10 : R 1 a f) (h11 : R 2 b f) : False := by
  have m0 := g.first.inside;have o0 := g.first.ok
  have m1 := g.second.inside;have o1 := g.second.ok
  have m2 := g.third.inside;have o2 := g.third.ok
  simp only [Box.ok,R] at *
  apply converge (x:=a.b) (y:=b.d) (z:=a.f) g.part (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  simp <;> omega

theorem tri3 (g : Table s a b c d e f) (h0 : R 0 a b) (h1 : R 0 a c) (h3 : R 1 a d) (h4 : R 2 b d) (h5 : R 2 c d) (h6 : R 1 a e) (h7 : R 2 b e) (h8 : R 2 c e) (h10 : R 1 a f) (h11 : R 2 b f) (h12 : R 2 c f) : False := by
  have m0 := g.first.inside;have o0 := g.first.ok
  have m1 := g.second.inside;have o1 := g.second.ok
  have m3 := g.fourth.inside;have o3 := g.fourth.ok
  simp only [Box.ok,R] at *
  apply converge (x:=a.b) (y:=(max b.d c.d)) (z:=a.f) g.part (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  simp <;> omega

theorem tri4 (g : Table s a b c d e f) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h6 : R 1 a e) (h7 : R 1 b e) (h8 : R 2 c e) (h9 : R 2 d e) (h10 : R 1 a f) (h11 : R 1 b f) (h12 : R 2 c f) (h13 : R 2 d f) : False := by
  have m0 := g.first.inside;have o0 := g.first.ok
  have m2 := g.third.inside;have o2 := g.third.ok
  have m4 := g.fifth.inside;have o4 := g.fifth.ok
  simp only [Box.ok,R] at *
  apply converge (x:=(max a.b b.b)) (y:=(max c.d d.d)) (z:=(max a.f b.f)) g.part (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  simp <;> omega

end SixTiles
