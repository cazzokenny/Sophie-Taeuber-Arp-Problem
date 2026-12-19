import Plus.RayLine
open Poly
namespace HalfNet
open D
set_option maxHeartbeats 2200000

variable {ps : List Box} {v w u : V} {s : Int} {wide : Bool} {p q : Box}
theorem guard (b : Mesh s wide ps) (j : joint ps v) (P : p∈ps) (Q : q∈ps) (n : p≠q) :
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

theorem common (b : Mesh s wide ps) (a : joint ps v) (c : joint ps w) (d : joint ps u) :
    ∃ p∈ps, touch p v ∧ touch p w ∧ touch p u := by
  obtain ⟨i,j,k,⟨m,h⟩,⟨f,g⟩,⟨e,l⟩,x,y,z⟩ := a
  have := guard b c m f x;have := guard b c m e y;have := guard b c f e z
  have := guard b d m f x;have := guard b d m e y;have := guard b d f e z
  by_cases hi : touch i w ∧ touch i u
  · exact ⟨i,m,h,hi⟩
  by_cases hj : touch j w ∧ touch j u
  · exact ⟨j,f,g,hj⟩
  exact ⟨k,e,l,by grind⟩

theorem another (b : Mesh s wide ps) (a : joint ps v) (c : joint ps w) (p : Box) :
    ∃ q∈ps, p≠q ∧ touch q v ∧ touch q w := by
  obtain ⟨i,j,k,⟨m,h⟩,⟨f,g⟩,⟨e,l⟩,x,y,z⟩ := a
  have := guard b c m f x;have := guard b c m e y;have := guard b c f e z
  by_cases hi : p≠i ∧ touch i w
  · exact ⟨i,m,hi.1,h,hi.2⟩
  by_cases hj : p≠j ∧ touch j w
  · exact ⟨j,f,hj.1,g,hj.2⟩
  exact ⟨k,e,by grind⟩

def shared (p : Box) (v w : V) :=
  (v.x=w.x ∧ (v.x=p.a ∨ v.x=p.b)) ∨ (v.y=w.y ∧ (v.y=p.c ∨ v.y=p.d)) ∨
  (v.z=w.z ∧ (v.z=p.e ∨ v.z=p.f))

theorem edge (b : Mesh s wide ps) (a : joint ps v) (c : joint ps w)
    (m : p∈ps) (l : touch p v) (r : touch p w) : shared p v w := by
  obtain ⟨q,f,k,g,h⟩ := another b a c p
  have := b.sep _ m _ f k
  simp only [split,touch,shared] at *
  omega

theorem third (a : joint ps v) (p q : Box) :
    ∃ r∈ps, p≠r ∧ q≠r ∧ touch r v := by
  obtain ⟨i,j,k,⟨m,h⟩,⟨f,g⟩,⟨e,l⟩,x,y,z⟩ := a
  by_cases hi : p≠i ∧ q≠i
  · exact ⟨i,m,hi.1,hi.2,h⟩
  by_cases hj : p≠j ∧ q≠j
  · exact ⟨j,f,hj.1,hj.2,g⟩
  exact ⟨k,e,by grind⟩
end HalfNet
