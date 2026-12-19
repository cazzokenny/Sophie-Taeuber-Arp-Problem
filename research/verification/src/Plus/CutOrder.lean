import Plus.CutAxes
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
namespace Cut20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}


def flatEnd (q : Box) := q.e=q.b+q.c ∨ q.f=q.a+q.d

theorem opposed (g : EqualGrid s p ps) (e : exceptions ps=[C,D])
    (a : flatEnd C) (b : flatEnd D) :
    unpaired s C D .y ∨ unpaired s D C .y := by
  have h := (threeCounts g 0).1
  rw [e] at h
  have v := g.ok _ (inPair e).1;have w := g.ok _ (inPair e).2
  simp only [lengthDiff,J,agg,Int.one_mul] at h
  unfold flatEnd at a b;unfold Box.ok at v w
  have j (q r : Box) (u : q.e=q.b+q.c) (z : r.f=r.a+r.d) : unpaired s q r .y := by
    simp [unpaired,tile,number,axes,row,mirror,Two20.lower,Two20.upper,u,z,Rat.intCast_sub] <;> grind
  rcases (show (C.e=C.b+C.c ∧ D.f=D.a+D.d) ∨ (D.e=D.b+D.c ∧ C.f=C.a+C.d) by omega)
    with ⟨x,y⟩|⟨x,y⟩
  · exact .inl (j _ _ x y)
  exact .inr (j _ _ x y)

theorem reverseCover {q : Box} (a : Covers q ps) : Covers q ps.reverse := by
  intro t
  have f {l r : List Box} (v : l.Perm r) : mass t l=mass t r := by
    induction v with
    | nil => rfl
    | cons _ _ ih => simp only [mass,ih]
    | swap => simp only [mass];omega
    | trans _ _ ih j => exact ih.trans j
  exact (f (List.reverse_perm ps)).trans (a t)

theorem reverseGrid (g : EqualGrid s p ps) (e : exceptions ps=[C,D]) :
    EqualGrid s p ps.reverse ∧ exceptions ps.reverse=[D,C] := by
  refine ⟨⟨g.side,by simp [g.count],fun q w => g.ok q (List.mem_reverse.mp w),
    fun q w => g.areas q (List.mem_reverse.mp w),reverseCover g.cover⟩,?_⟩
  unfold exceptions at *;rw [List.filter_reverse,e];rfl

theorem restoreOrder (a : Layout s k m p ps.reverse C D) : Layout s k m p ps C D := by
  obtain ⟨t,i,h,j,w,x,y,v,z,b,c,d,f,l,g⟩ := a
  rw [List.filter_reverse] at l
  exact ⟨t,i,h,j,w,x,y,v,z,b,c,d,f,by simpa using reverseCover l,
    fun q r => g q (List.mem_reverse.mpr r)⟩

theorem sameBalance (g : EqualGrid s p ps) (e : exceptions ps=[C,D]) :
    imbalance s D=imbalance s C := by
  unfold imbalance;rw [opposite g e];grind

theorem divideBound {x : Rat} (a : 0<p) (h : (r:Rat)≤p*x) :
    (r:Rat)/p≤x ∧ (x=(r:Rat)/p → (p:Rat)*x=r) := by
  have i := Rat.natCast_pos.mpr a
  have z := Rat.div_mul_cancel (a:=(r:Rat)) (b:=(p:Rat)) (by grind)
  exact ⟨Rat.le_of_mul_le_mul_right (by rw [z,Rat.mul_comm x];exact h) i,by intro v;rw [v,Rat.mul_comm,z]⟩
end Cut20
