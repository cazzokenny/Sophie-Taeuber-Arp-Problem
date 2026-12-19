import Plus.TransferBoxes
open Contact hiding side cost
open Rect Two20
namespace Transfer19
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {p m n j : Nat} {x y z a b h w : Rat}
  {xs ys zs us vs : List Box} {e v : Box}


theorem diffPerm (v : xs.Perm ys) (g : Different xs) : Different ys :=
  (List.Perm.pairwise_iff (R:=fun (a b : Box) => a.w≠b.w) (fun h => Ne.symm h) v).mp g

def horizontal (x y z : Rat) : Box := ⟨0,x,z,y⟩
def vertical (x y z : Rat) : Box := ⟨z,y,0,x⟩

theorem insertStrip (q : Two a z x (n+1) xs ys)
    (s : Split20.State a x y (n+2)) (r : Split20.State a z x (n+1))
    (l : z<x) (p1 : x*(y-z)=a) :
    Two a x y (n+2) (horizontal x y z::ys) (vertical x y z::xs) := by
  have z0 := r.pos;have x0 := s.pos;have h := s.order
  have low : y-z<x := by
    have m := r.product
    rw [Rat.natCast_add,show ((1:Nat):Rat)=1 by decide] at m
    have i := Rat.mul_nonneg (Rat.natCast_nonneg (a:=n)) (show 0≤a by have := r.area;grind)
    have j : y-z≤z := Rat.le_of_mul_le_mul_right (by grind) x0
    grind
  have b1 : x<bound x y := by unfold bound;split <;> grind
  obtain ⟨A,B,D⟩ := q
  rw [show bound z x=x by exact if_pos l] at A B
  have step (e : Box) (v : e∈ys++xs) : e.w<x ∧ y-z<e.w := by
    have d : e.w*e.h=a ∧ e.w<x ∧ e.h<x ∧ 0<e.w := by
      rcases List.mem_append.mp v with v|v
      · have := B.fit e v;simp only [Split20.inside,Box.w] at this ⊢;grind
      have := A.fit e v;simp only [Split20.inside,Box.w] at this ⊢;grind
    have j := Rat.mul_lt_mul_of_pos_left d.2.2.1 d.2.2.2
    exact ⟨d.2.1,Rat.lt_of_mul_lt_mul_right (by grind) (by grind : 0≤x)⟩
  refine ⟨⟨by rw [List.length_cons,B.size],?_,?_⟩,⟨by rw [List.length_cons,A.size],?_,?_⟩,?_⟩
  · intro d n
    rcases List.mem_cons.mp n with rfl|n
    · simp only [Split20.inside,horizontal,Box.w,Box.h];grind
    have := B.fit d n;simp only [Split20.inside] at this ⊢;grind
  · intro f g;rw [cons,B.fill];simp only [horizontal,weight];grind
  · intro d n
    rcases List.mem_cons.mp n with rfl|n
    · simp only [Split20.inside,vertical,Box.w,Box.h];grind
    have := A.fit d n;simp only [Split20.inside] at this ⊢;grind
  · intro f g;rw [cons,A.fill];simp only [vertical,weight];grind
  rw [List.cons_append]
  apply diffPerm (List.Perm.cons _ List.perm_middle.symm)
  rw [Different,List.pairwise_cons,List.forall_mem_cons,List.pairwise_cons]
  refine ⟨⟨?_,?_⟩,?_,diffPerm List.perm_append_comm D⟩
  · simp only [horizontal,vertical,Box.w];grind
  · intro e v;have := step e v;simp only [horizontal,Box.w] at this ⊢;grind
  intro e v;have := step e v;simp only [vertical,Box.w] at this ⊢;grind

end Transfer19
