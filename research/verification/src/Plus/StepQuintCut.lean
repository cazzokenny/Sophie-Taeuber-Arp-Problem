import Plus.StepQuintCorner
import Plus.StepQuadResult
open Poly Junction Peel Few HalfNet
namespace Quint05
set_option maxHeartbeats 3000000
variable {s : Int} {a b c d e p q : Box}

open Arm05 Net45
theorem Table.noSide (g : Table s a b c d e) : ¬ Side [a,b,c,d,e] (span s) s :=
  fun y => Quad05.noFour p17 (by decide) g.pos
    (residual p17 (by decide) g.pos (fifthChild g.pos g.wide g.part rfl y))
theorem Table.noSlant (g : Table s a b c d e) : ¬ Slant [a,b,c,d,e] (span s) s :=
  (fifthRigid g.wide g.pos).noSlant p17 (by decide) g.pos g.part rfl

theorem cut10 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 0 a c) (h3 : R 0 a d) (h6 : R 0 a e) : False := by
  have w := g.wide
  have u := g.first.ok
  have m := g.first.inside
  have v := g.fifth.ok
  have n := g.fifth.inside
  apply g.noSide;left
  simp only [R,Box.ok] at *
  refine ⟨a.b,by omega,by omega,?_⟩
  intro r i
  simp only [List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl|rfl|rfl|rfl|rfl <;> omega

theorem cut20 (g : Table s a b c d e) (h1 : R 0 a c) (h2 : R 0 b c) (h3 : R 0 a d) (h4 : R 0 b d) (h6 : R 0 a e) (h7 : R 0 b e) : False := by
  have w := g.wide
  have u := g.first.ok
  have m := g.first.inside
  have v := g.fifth.ok
  have n := g.fifth.inside
  apply g.noSide;left
  simp only [R,Box.ok] at *
  refine ⟨max a.b b.b,by omega,by omega,?_⟩
  intro r i
  simp only [List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl|rfl|rfl|rfl|rfl <;> omega

theorem loop30 (g : Table s a b c d e) (h0 : R 0 a b) (h1 : R 3 a c) (h2 : R 0 b c) : False := by
  have o0 := g.first.ok
  have o1 := g.second.ok
  have o2 := g.third.ok
  simp only [R,Box.ok] at *;omega

theorem loop40 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h3 : R 3 a d) (h5 : R 0 c d) : False := by
  have o0 := g.first.ok
  have o1 := g.second.ok
  have o2 := g.third.ok
  have o3 := g.fourth.ok
  simp only [R,Box.ok] at *;omega

theorem loop50 (g : Table s a b c d e) (h0 : R 0 a b) (h2 : R 0 b c) (h5 : R 0 c d) (h6 : R 3 a e) (h9 : R 0 d e) : False := by
  have o0 := g.first.ok
  have o1 := g.second.ok
  have o2 := g.third.ok
  have o3 := g.fourth.ok
  have o4 := g.fifth.ok
  simp only [R,Box.ok] at *;omega

theorem cut11 (g : Table s a b c d e) (h0 : R 1 a b) (h1 : R 1 a c) (h3 : R 1 a d) (h6 : R 1 a e) : False := by
  have w := g.wide
  have u := g.first.ok
  have m := g.first.inside
  have v := g.fifth.ok
  have n := g.fifth.inside
  apply g.noSlant
  simp only [R,Box.ok] at *
  refine ⟨a.f,by omega,by omega,?_⟩
  intro r i
  simp only [List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl|rfl|rfl|rfl|rfl <;> omega

theorem cut21 (g : Table s a b c d e) (h1 : R 1 a c) (h2 : R 1 b c) (h3 : R 1 a d) (h4 : R 1 b d) (h6 : R 1 a e) (h7 : R 1 b e) : False := by
  have w := g.wide
  have u := g.first.ok
  have m := g.first.inside
  have v := g.fifth.ok
  have n := g.fifth.inside
  apply g.noSlant
  simp only [R,Box.ok] at *
  refine ⟨max a.f b.f,by omega,by omega,?_⟩
  intro r i
  simp only [List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl|rfl|rfl|rfl|rfl <;> omega

theorem loop31 (g : Table s a b c d e) (h0 : R 1 a b) (h1 : R 4 a c) (h2 : R 1 b c) : False := by
  have o0 := g.first.ok
  have o1 := g.second.ok
  have o2 := g.third.ok
  simp only [R,Box.ok] at *;omega

theorem loop41 (g : Table s a b c d e) (h0 : R 1 a b) (h2 : R 1 b c) (h3 : R 4 a d) (h5 : R 1 c d) : False := by
  have o0 := g.first.ok
  have o1 := g.second.ok
  have o2 := g.third.ok
  have o3 := g.fourth.ok
  simp only [R,Box.ok] at *;omega

theorem loop51 (g : Table s a b c d e) (h0 : R 1 a b) (h2 : R 1 b c) (h5 : R 1 c d) (h6 : R 4 a e) (h9 : R 1 d e) : False := by
  have o0 := g.first.ok
  have o1 := g.second.ok
  have o2 := g.third.ok
  have o3 := g.fourth.ok
  have o4 := g.fifth.ok
  simp only [R,Box.ok] at *;omega

theorem cut12 (g : Table s a b c d e) (h0 : R 2 a b) (h1 : R 2 a c) (h3 : R 2 a d) (h6 : R 2 a e) : False := by
  have w := g.wide
  have u := g.first.ok
  have m := g.first.inside
  have v := g.fifth.ok
  have n := g.fifth.inside
  apply g.noSide;right
  simp only [R,Box.ok] at *
  refine ⟨a.d,by omega,by omega,?_⟩
  intro r i
  simp only [List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl|rfl|rfl|rfl|rfl <;> omega

theorem cut22 (g : Table s a b c d e) (h1 : R 2 a c) (h2 : R 2 b c) (h3 : R 2 a d) (h4 : R 2 b d) (h6 : R 2 a e) (h7 : R 2 b e) : False := by
  have w := g.wide
  have u := g.first.ok
  have m := g.first.inside
  have v := g.fifth.ok
  have n := g.fifth.inside
  apply g.noSide;right
  simp only [R,Box.ok] at *
  refine ⟨max a.d b.d,by omega,by omega,?_⟩
  intro r i
  simp only [List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl|rfl|rfl|rfl|rfl <;> omega

theorem loop32 (g : Table s a b c d e) (h0 : R 2 a b) (h1 : R 5 a c) (h2 : R 2 b c) : False := by
  have o0 := g.first.ok
  have o1 := g.second.ok
  have o2 := g.third.ok
  simp only [R,Box.ok] at *;omega

theorem loop42 (g : Table s a b c d e) (h0 : R 2 a b) (h2 : R 2 b c) (h3 : R 5 a d) (h5 : R 2 c d) : False := by
  have o0 := g.first.ok
  have o1 := g.second.ok
  have o2 := g.third.ok
  have o3 := g.fourth.ok
  simp only [R,Box.ok] at *;omega

theorem loop52 (g : Table s a b c d e) (h0 : R 2 a b) (h2 : R 2 b c) (h5 : R 2 c d) (h6 : R 5 a e) (h9 : R 2 d e) : False := by
  have o0 := g.first.ok
  have o1 := g.second.ok
  have o2 := g.third.ok
  have o3 := g.fourth.ok
  have o4 := g.fifth.ok
  simp only [R,Box.ok] at *;omega

end Quint05
