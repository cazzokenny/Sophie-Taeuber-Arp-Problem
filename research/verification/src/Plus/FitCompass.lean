import Plus.FitResult
open Contact Rect
namespace Fit20
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {p m n : Nat} {d s k i j a b : Int} {e v : Box} {xs ys zs : List Box}
  {q C D : Poly.Box} {ps : List Poly.Box} {X Y x y h w : Rat}
open Split20 Poly.Edge
variable {g : I} {top : Bool} {idx : choices m}

def first (s k : Int) (q : Poly.Box) := northEnd s k q ∧ q.a= -s
def last (s k : Int) (q : Poly.Box) := southEnd s k q ∧ q.e= -s

/-- Locate the pentagons at the two clipped corners at offset zero. -/
theorem markers (U : Scale p d s k) (h : Core p m zs) (v : clear d zs)
    (f : Panel p m xs) (g : Panel p m ys) (u : clear d xs) (w : clear d ys)
    (r : p=3*m+2) :
    ∃ C D,exceptions (layout s k d xs ys zs)=[C,D] ∧ first s k C ∧ last s k D ∧ Poly.sides C=5 := by
  obtain ⟨_,_,us,vs,e,t,rfl,b,l,o⟩ := h
  simp only [clear,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at v
  rw [List.forall_mem_append] at b
  have j := fun z a => normalMeasure U (v.1.1 z a) (b.1 z a)
  have n := fun z a => normalMeasure U (v.2.1 z a) (b.2 z a)
  have x := upperMeasure U v.1.2 l
  have y := lowerMeasure U v.2.2 o
  have i := (panelList U r f u true).2.2
  have a := (panelList U r g w false).2.2
  have q : (grid d e).l=0 := Rat.intCast_inj.mp (v.1.2.1.trans (by rw [l.2.1];exact (Peel.zero d).symm))
  have z : (grid d t).b=0 := Rat.intCast_inj.mp (v.2.2.2.2.1.trans (by rw [o.2.1];exact (Peel.zero d).symm))
  refine ⟨_,_,?_,⟨x.2.2.2,by simp [mid,q]⟩,⟨y.2.2.2,by simp [mid,z]⟩,x.2.2.1⟩
  have a1 := noEx (d:=d) (xs:=us) (mid s) (fun t b => (j t b).2)
  have b1 := noEx (d:=d) (xs:=vs) (mid s) (fun t b => (n t b).2)
  rw [layout,exJoin,exJoin,i,a]
  unfold paint at a1 b1 ⊢
  simp only [List.map_append,exJoin,a1,b1,List.nil_append]
  simp [exceptions,x.2.1,y.2.1]

theorem respect {A B : Poly.Box} (v : Poly.Cong A B) : para A ↔ para B := by
  have i := Poly.perm3 v.perm
  unfold para;omega

theorem only (l : 0<k) (u : k<s) (a : first s k C) (v : C.ok) (z5 : Poly.sides C=5)
    (t : n<12) (f : first s k (Poly.oriented C n) ∨ last s k (Poly.oriented C n)) :
    n=0 ∨ n=11 := by
  have z4 := Cut20.fiveEdges z5 (.inl a.1.1.symm)
  simp only [first,last,northEnd,southEnd,Poly.Box.ok] at a f v
  rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 by omega)
    with z|z|z|z|z|z|z|z|z|z|z|z <;> rw [z] at f ⊢ <;> simp [Poly.oriented,Poly.turns,Poly.turn,Poly.mirror] at f ⊢ <;> omega

theorem reduce {qs : List Poly.Box}
    (l : 0<k) (u : k<s) (a : ∃ C D,exceptions ps=[C,D] ∧ first s k C ∧ last s k D ∧ Poly.sides C=5)
    (b : ∃ C D,exceptions qs=[C,D] ∧ first s k C ∧ last s k D ∧ Poly.sides C=5)
    (g : EqualGrid s p ps) (h : Poly.SameLayout ps qs) :
    ps.Perm qs ∨ (ps.map swapZ).Perm qs := by
  obtain ⟨A,B,e,f,_,e5⟩ := a
  obtain ⟨C,D,w,i,j,_⟩ := b
  obtain ⟨n,t,v⟩ := h
  have m : A∈exceptions ps := by rw [e];simp
  obtain ⟨x,y⟩ := List.mem_filter.mp m
  have z : ¬para A := by simpa using y
  have d : Poly.oriented A n∈qs := v.mem_iff.mp (List.mem_map_of_mem x)
  have r : Poly.oriented A n∈exceptions qs :=
    List.mem_filter.mpr ⟨d,decide_eq_true (fun c => z ((respect (Poly.orientation A n)).mpr c))⟩
  rw [w] at r
  simp only [List.mem_cons,List.not_mem_nil,or_false] at r
  have h1 : first s k (Poly.oriented A n) ∨ last s k (Poly.oriented A n) := by
    rcases r with r|r <;> rw [r] <;> simp [i,j]
  rcases only l u f (g.ok A x) e5 t h1 with rfl|rfl
  · left;simpa [Poly.oriented,Poly.turns] using v
  right;simpa [Poly.oriented,Poly.turns,Poly.turn,Poly.mirror,swapZ] using v
end Fit20
