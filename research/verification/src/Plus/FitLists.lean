import Plus.FitStretch
open Contact Rect
namespace Fit20
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {p m n : Nat} {d s k i j a b : Int} {e v : Box} {xs ys zs : List Box}
  {q C D : Poly.Box} {ps : List Poly.Box} {X Y x y h w : Rat}
open Split20 Poly.Edge
variable {g : I} {top : Bool} {idx : choices m}

/-- Parallel lists of rectangles and their actual polygonal images. -/
inductive Tracked (p : Nat) (d s : Int) : List Box → List Poly.Box → Prop
  | nil : Tracked p d s [] []
  | cons {e q xs ps} (f : measured p d s e q) (tail : Tracked p d s xs ps) :
    Tracked p d s (e::xs) (q::ps)

theorem record (f : I → Poly.Box) (m : ∀ e∈xs,measured p d s e (f (grid d e))) :
    Tracked p d s xs (paint d f xs) := by
  induction xs with
  | nil => exact .nil
  | cons e xs ih =>
    rw [List.forall_mem_cons] at m
    exact .cons m.1 (ih m.2)

theorem Tracked.add {qs : List Poly.Box} (u : Tracked p d s xs ps) (v : Tracked p d s ys qs) :
    Tracked p d s (xs++ys) (ps++qs) := by
  induction u with
  | nil => exact v
  | cons f _ ih => exact .cons f ih

theorem Tracked.all (u : Tracked p d s xs ps) (h : q∈ps) :
    ∃ e∈xs,measured p d s e q := by
  induction u with
  | nil => simp at h
  | cons f _ ih =>
    rcases List.mem_cons.mp h with rfl|k
    · exact ⟨_,List.mem_cons_self,f⟩
    obtain ⟨e,a,b⟩ := ih k
    exact ⟨e,List.mem_cons_of_mem _ a,b⟩

theorem incompatible {y₁ : Box} (v : measured p d s e C) (w : measured p d s y₁ D) (z : unequal e y₁) :
    ¬Poly.Cong C D := by
  intro h
  obtain ⟨_,a⟩ := v.2.2
  obtain ⟨_,b⟩ := w.2.2
  exact z (Peel.shape_eq (a.symm.trans ((Peel.conKey h d).trans b))).2

theorem Tracked.distinct (u : Tracked p d s xs ps) (z : xs.Pairwise unequal) :
    ps.Pairwise (fun a b => ¬Poly.Cong a b) := by
  induction u with
  | nil => simp
  | cons f t ih =>
    rw [List.pairwise_cons] at z ⊢
    refine ⟨?_,ih z.2⟩
    intro q h
    obtain ⟨e,r,g⟩ := t.all h
    exact incompatible f g (z.1 _ r)

theorem noEx (f : I → Poly.Box) (h : ∀ e∈xs,para (f (grid d e))) :
    exceptions (paint d f xs)=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro q m
  obtain ⟨e,v,rfl⟩ := List.mem_map.mp m
  simp [h e v]

theorem exJoin (ps qs : List Poly.Box) :
    exceptions (ps++qs)=exceptions ps++exceptions qs := List.filter_append _ _

variable (U : Scale p d s k)
include U

theorem panelList (r : p=3*m+2) (f : Panel p m xs) (v : clear d xs) (top : Bool) :
    Sheet d (s-k) s xs ∧ Tracked p d s xs (paint d (arm s k top) xs) ∧
    exceptions (paint d (arm s k top) xs)=[] := by
  have h (e : Box) (w : e∈xs) : measured p d s e (arm s k top (grid d e)) ∧
      para (arm s k top (grid d e)) := by
    obtain ⟨a,b,c⟩ := f.good e w
    obtain ⟨i,j,l,o⟩ := v e w
    exact plainMeasure U (v e w) (armForm _ _ _ (i.lt j U.pos a) (l.lt o U.pos b)) c
  exact ⟨⟨v,fun e m => ⟨(f.good e m).1,(f.good e m).2.1⟩,_,_,U.across r,U.hex,f.fill⟩,
    record _ (fun e w => (h e w).1),noEx _ (fun e w => (h e w).2)⟩

def Ends (s k : Int) (ps : List Poly.Box) :=
  ∃ C D,exceptions ps=[C,D] ∧ Poly.sides C=5 ∧ Poly.sides D=5 ∧
  northEnd s k C ∧ southEnd s k D

theorem coreList (f : Core p m zs) (g : clear d zs) :
    Sheet d (s+k) (s+k) zs ∧ Tracked p d s zs (paint d (mid s) zs) ∧
    Ends s k (paint d (mid s) zs) := by
  obtain ⟨_,fill,xs,ys,e,v,rfl,h,m,n⟩ := f
  simp only [clear,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at g
  have u := upperMeasure U g.1.2 m
  have w := lowerMeasure U g.2.2 n
  rw [List.forall_mem_append] at h
  have j := fun t a => normalMeasure U (g.1.1 t a) (h.1 t a)
  have l := fun t a => normalMeasure U (g.2.1 t a) (h.2 t a)
  refine ⟨⟨?_,?_,_,_,U.outer,U.outer,fill⟩,record _ ?_,_,_,?_,u.2.2.1,w.2.2.1,u.2.2.2,w.2.2.2⟩
  · simpa only [clear,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] using g
  · have r {e : Box} (y : Split20.inside (side p) (side p) e) : e.l<e.r ∧ e.b<e.t := ⟨y.2.1,y.2.2.2.2.1⟩
    simp only [List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨⟨fun t a => r (h.1 t a).1,r m.1⟩,fun t a => r (h.2 t a).1,r n.1⟩
  · simp only [List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨⟨fun t a => (j t a).1,u.1⟩,fun t a => (l t a).1,w.1⟩
  · have a := noEx (d:=d) (xs:=xs) (mid s) (fun t b => (j t b).2)
    have b := noEx (d:=d) (xs:=ys) (mid s) (fun t b => (l t b).2)
    unfold paint at a b ⊢
    simp only [List.map_append,exJoin,a,b,List.nil_append]
    simp [exceptions,u.2.1,w.2.1]
end Fit20
