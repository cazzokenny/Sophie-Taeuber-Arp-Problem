import Plus.FitLists
open Contact Rect
namespace Fit20
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {p m n : Nat} {d s k i j a b : Int} {e v : Box} {xs ys zs : List Box}
  {q C D : Poly.Box} {ps : List Poly.Box} {X Y x y h w : Rat}
open Split20 Poly.Edge
variable {g : I} {top : Bool} {idx : choices m}

theorem assemble (U : Scale p d s k) (r : p=3*m+2)
    (a : Panel p m xs) (b : Panel p m ys) (c : Core p m zs)
    (h : clear d (zs++(xs++ys))) :
    EqualGrid s p (layout s k d xs ys zs) ∧ Ends s k (layout s k d xs ys zs) ∧
    Tracked p d s (zs++(xs++ys)) (layout s k d xs ys zs) := by
  simp only [clear,List.forall_mem_append] at h
  obtain ⟨u,i,t⟩ := panelList U r a h.2.1 true
  obtain ⟨v,j,w⟩ := panelList U r b h.2.2 false
  obtain ⟨f,l,C,D,y,z,g,o⟩ := coreList U c h.1
  have q := l.add (i.add j)
  have ok (e) (p1 : e∈layout s k d xs ys zs) : e.ok ∧ (p:Int)*e.area=6*s^2 := by
    obtain ⟨_,_,x1,x2,_⟩ := q.all p1
    exact ⟨x1,x2⟩
  refine ⟨⟨by have := U.leg;have := U.less;omega,?_,fun e m => (ok e m).1,fun e m => (ok e m).2,
    union U.pos U.leg U.less u v f⟩,⟨C,D,?_,z,g,o⟩,q⟩
  · simp only [layout,paint,List.length_map,List.length_append,c.len,a.len,b.len];omega
  unfold layout;rw [exJoin,exJoin,y,t,w];rfl

def Equality (p : Nat) (s : Int) (ps : List Poly.Box) :=
  ∃ C D,exceptions ps=[C,D] ∧ Poly.sides C=5 ∧ Poly.sides D=5 ∧
    ∃ i : Two20.Axis,Cut20.parallel i C ∧ Cut20.parallel i D ∧ Two20.imbalance s C=2/(p:Rat)

theorem sharp (U : Scale p d s k) (g : EqualGrid s p ps) (h : Ends s k ps) : Equality p s ps := by
  obtain ⟨C,D,e,c,b,⟨o,w,_⟩,⟨x,y,_⟩⟩ := h
  have v : Two20.Caps C D k := ⟨U.leg,o,w,x,y⟩
  refine ⟨C,D,e,c,b,.y,.inl o,.inr x,?_⟩
  rw [(Two20.capValue g e v).1]
  have i := Peel.castPos U.pos
  have f := U.hex
  have j := U.short
  unfold Peel.sc at f j
  rw [f,j,Rat.div_def,Rect.invert (by have := Peel.castPos g.side;grind) (by grind)]
  rw [show 2*(d:Rat)*((p:Rat)⁻¹*(d:Rat)⁻¹)=2*(p:Rat)⁻¹*((d:Rat)*(d:Rat)⁻¹) by grind,
    Rat.mul_inv_cancel _ (by grind),Rat.mul_one]

theorem perfect (l : 2≤p) (g : EqualGrid s p ps)
    (z : ps.Pairwise (fun a b => ¬Poly.Cong a b)) : Poly.Dissection s p ps := by
  refine ⟨g.side,l,g.count,g.ok,g.cover,?_,z⟩
  intro q h
  rw [Poly.count_area q (g.ok q h),Int.mul_comm,g.areas _ h];grind

/-- Every admissible even split works. The denominator choice may be
increased by any positive integer. -/
theorem buildPerfect (hp : Poly.IsPrime p) (hq : Poly.IsPrime (p+2)) (lp : 11≤p)
    (r : p=3*m+2) (l : 3≤m) (o : m%2=1) (H : Split20.Built p idx xs ys)
    {us vs : List Box} (u : Square m us) (v : Square m vs)
    (w : (us++vs).Pairwise (fun e f => e.w≠f.w))
    (cl : clear d (join (side p) xs ys++(panels p m us++panels p m vs))) (hd : 0<d) :
    let ps := layout (p*d) (2*d) d (panels p m us) (panels p m vs) (join (side p) xs ys)
    Poly.Dissection (p*d) p ps ∧ Equality p (p*d) ps := by
  have U := make hd (show 2<p by omega)
  obtain ⟨g,e,j⟩ := assemble U r (enlarge r u) (enlarge r v) (core r l o H) cl
  have h := joinedDistinct r l o hq H u v (panelsDistinct hp r u v w)
  exact ⟨perfect (by omega) g (j.distinct h),sharp U g e⟩

def Achieved (p : Nat) := ∃ s ps,Poly.Dissection s p ps ∧ Equality p s ps

theorem sufficiency (hp : Poly.IsPrime p) (hq : Poly.IsPrime (p+2)) (lp : 11≤p)
    (u : Join20.Squares (p/3)) : Achieved p := by
  obtain ⟨l,r,o⟩ := Split20.size hp hq lp
  obtain ⟨us,vs,a,b,w⟩ := u
  let i : choices (p/3) := ⟨0,by omega⟩
  obtain ⟨xs,ys,H⟩ := middle r l o i
  obtain ⟨d,hd,t⟩ := (clearAll (join (side p) xs ys++(panels p (p/3) us++panels p (p/3) vs))).some
  exact ⟨_,_,buildPerfect hp hq lp r l o H a b w t hd⟩

/-- Study 20, Theorem C in the same grid model as Theorem B. -/
theorem theoremC (hp : Poly.IsPrime p) (hq : Poly.IsPrime (p+2)) (lp : 11≤p) :
    Achieved p ↔ Join20.Squares (p/3) := by
  constructor
  · rintro ⟨s,ps,g,C,D,e,a,b,i,c,f,y⟩
    exact Join20.theoremC_forward hp hq lp g e a b i c f y
  exact sufficiency hp hq lp
end Fit20
