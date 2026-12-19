import Plus.StepQuadWindow
open Poly HalfNet
namespace Quad05
open HalfNet.D
set_option maxHeartbeats 3000000
variable {ps : List Box} {v w u : V} {P p q r : Box} {d e : D}

theorem boxGuard (b : Quad P ps) (j : joint ps v) (P : p∈ps) (Q : q∈ps) (n : p≠q) :
    touch p v ∨ touch q v := by
  obtain ⟨a,c,d,⟨m,h⟩,⟨f,g⟩,⟨k,l⟩,x,y,z⟩ := j
  by_cases e : touch p v ∨ touch q v
  · exact e
  have d1 := List.length_erase_of_mem P
  have t1 : q∈ps.erase p := (List.mem_erase_of_ne n.symm).mpr Q
  have d2 := List.length_erase_of_mem t1
  have t2 : a∈(ps.erase p).erase q := by
    rw [List.mem_erase_of_ne (show a≠q by grind),List.mem_erase_of_ne (show a≠p by grind)];exact m
  have d3 := List.length_erase_of_mem t2
  have t3 : c∈((ps.erase p).erase q).erase a := by
    rw [List.mem_erase_of_ne x.symm,List.mem_erase_of_ne (show c≠q by grind),
      List.mem_erase_of_ne (show c≠p by grind)];exact f
  have d4 := List.length_erase_of_mem t3
  have t4 : d∈(((ps.erase p).erase q).erase a).erase c := by
    rw [List.mem_erase_of_ne z.symm,List.mem_erase_of_ne y.symm,
      List.mem_erase_of_ne (show d≠q by grind),List.mem_erase_of_ne (show d≠p by grind)];exact k
  have := List.length_pos_of_mem t4
  have := b.size
  omega

theorem boxCommon (b : Quad P ps) (a : joint ps v) (c : joint ps w) (d : joint ps u) :
    ∃ p∈ps, touch p v ∧ touch p w ∧ touch p u := by
  obtain ⟨i,j,k,⟨m,h⟩,⟨f,g⟩,⟨e,l⟩,x,y,z⟩ := a
  have := boxGuard b c m f x;have := boxGuard b c m e y;have := boxGuard b c f e z
  have := boxGuard b d m f x;have := boxGuard b d m e y;have := boxGuard b d f e z
  by_cases hi : touch i w ∧ touch i u
  · exact ⟨i,m,h,hi⟩
  by_cases hj : touch j w ∧ touch j u
  · exact ⟨j,f,g,hj⟩
  exact ⟨k,e,l,by grind⟩

theorem boxAnother (b : Quad P ps) (a : joint ps v) (c : joint ps w) (p : Box) :
    ∃ q∈ps, p≠q ∧ touch q v ∧ touch q w := by
  obtain ⟨i,j,k,⟨m,h⟩,⟨f,g⟩,⟨e,l⟩,x,y,z⟩ := a
  have := boxGuard b c m f x;have := boxGuard b c m e y;have := boxGuard b c f e z
  by_cases hi : p≠i ∧ touch i w
  · exact ⟨i,m,hi.1,h,hi.2⟩
  by_cases hj : p≠j ∧ touch j w
  · exact ⟨j,f,hj.1,g,hj.2⟩
  exact ⟨k,e,by grind⟩
theorem boxEdge (b : Quad P ps) (a : joint ps v) (c : joint ps w)
    (m : p∈ps) (l : touch p v) (r : touch p w) : shared p v w := by
  obtain ⟨q,f,k,g,h⟩ := boxAnother b a c p
  have := b.sep _ m _ f k
  simp only [split,touch,shared] at *
  omega
theorem boxLone (b : Quad P ps) (a : joint ps v) (c : joint ps w)
    (d : joint ps u) : ¬middle v w u := by
  intro h
  obtain ⟨p,m,i,j,k⟩ := boxCommon b a c d
  obtain ⟨q,f,h1,l,g⟩ := boxAnother b a d p
  obtain ⟨r,t,h2,h3,x⟩ := third c p q
  exact pinch h i k l g (b.ok _ m) (b.ok _ f) x (b.ok _ t) (b.sep _ m _ f h1)
    (b.sep _ m _ t h2) (b.sep _ f _ t h3)
theorem boxNotTri (b : Quad P ps) (m : p∈ps) : ¬tri p := by
  intro e
  apply b.nonsquare _ m (p.b-p.a)
  unfold Box.area
  rcases e with ⟨f,g,h⟩|⟨f,g,h⟩ <;> grind
theorem boxAtMostTwo (b : Quad P ps) (a : joint ps v) (c : joint ps w)
    (d : joint ps u) (n : v≠w) (k : v≠u) : w=u := by
  by_cases y : w=u
  · exact y
  obtain ⟨p,m,h,t,r⟩ := boxCommon b a c d
  exact False.elim (boxNotTri b m (triangle n k y h t r (b.ok _ m) (boxEdge b a c m h t)
    (boxEdge b a d m h r) (boxEdge b c d m t r) (boxLone b a c d) (boxLone b a d c) (boxLone b c a d)))

end Quad05
