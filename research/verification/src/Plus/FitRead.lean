import Plus.FitCompass
open Contact Rect
namespace Fit20
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {p m n : Nat} {d s k i j a b : Int} {e v : Box} {xs ys zs : List Box}
  {q C D : Poly.Box} {ps : List Poly.Box} {X Y x y h w : Rat}
open Split20 Poly.Edge
variable {g : I} {top : Bool} {idx : choices m}

def central (k : Int) (q : Poly.Box) := decide (q.b≤k ∧ q.f≤k)
def read (d s : Int) (q : Poly.Box) : Box :=
  ⟨((q.a+s:Int):Rat)/d,((q.b+s:Int):Rat)/d,((q.e+s:Int):Rat)/d,((q.f+s:Int):Rat)/d⟩
def extract (s k d : Int) (ps : List Poly.Box) := (ps.filter (central k)).map (read d s)

theorem flipRead (s k d : Int) (ps : List Poly.Box) :
    extract s k d (ps.map swapZ)=(extract s k d ps).map Box.flip := by
  have h : central k ∘ swapZ=central k := by
    funext q;simp [central,swapZ,and_comm]
  unfold extract;rw [List.filter_map,h,List.map_map,List.map_map];rfl

theorem discard (h : ∀ e∈xs,0<e.r) (c : clear d xs) (u : 0<d) (top : Bool) :
    (paint d (arm s k top) xs).filter (central k)=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro t m
  obtain ⟨e,i,rfl⟩ := List.mem_map.mp m
  have z := (c _ i).2.1.pos u (h e i)
  cases top <;> simp [central,arm] <;> omega

theorem Core.bounds (f : Core p m zs) : ∀ e∈zs,e.r≤Split20.side p ∧ e.t≤Split20.side p := by
  obtain ⟨_,_,xs,ys,v,w,rfl,l,j,k⟩ := f
  rw [List.forall_mem_append] at l
  have b {e : Box} (g : Split20.inside (Split20.side p) (Split20.side p) e) :
      e.r≤Split20.side p ∧ e.t≤Split20.side p := ⟨g.2.2.1,g.2.2.2.2.2⟩
  simp only [List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨⟨fun e h => b (l.1 _ h).1,b j.1⟩,fun e h => b (l.2 _ h).1,b k.1⟩

theorem recover (U : Scale p d s k) (H : Core p m zs)
    (a : ∀ e∈xs,0<e.r) (b : ∀ e∈ys,0<e.r)
    (g : clear d (zs++(xs++ys))) : extract s k d (layout s k d xs ys zs)=zs := by
  simp only [clear,List.forall_mem_append] at g
  have j : (paint d (mid s) zs).filter (central k)=paint d (mid s) zs := by
    apply List.filter_eq_self.mpr
    intro q l
    obtain ⟨e,u,rfl⟩ := List.mem_map.mp l
    obtain ⟨o,i⟩ := H.bounds _ u
    have x := (le U.pos (g.1 _ u).2.1 U.outer).mp o
    have y := (le U.pos (g.1 _ u).2.2.2 U.outer).mp i
    simp only [central,mid,decide_eq_true_eq];omega
  rw [extract,layout,List.filter_append,List.filter_append,j,
    discard a g.2.1 U.pos true,discard b g.2.2 U.pos false,List.nil_append,List.append_nil,
    paint,List.map_map]
  refine Eq.trans (b:=zs.map id) (List.map_congr_left ?_) (List.map_id zs)
  intro e h
  obtain ⟨l,r,i,t⟩ := g.1 _ h
  simp only [Function.comp_apply,id,read,mid,Int.sub_add_cancel,l.val U.pos,r.val U.pos,i.val U.pos,t.val U.pos]

theorem armEnd (z : Square m xs) (_r : p=3*m+2) : ∀ e∈panels p m xs,0<e.r := by
  intro e h
  obtain ⟨d,m1,rfl⟩ := List.mem_map.mp h
  obtain ⟨l,i,_⟩ := z.correct _ m1
  have t := z.lower
  exact Rat.mul_pos (Rat.natCast_pos.mpr (by omega : 0<3*m)) (by grind : 0<d.r)

theorem project {qs : List Poly.Box}
    (l : 0<k) (u : k<s) (a : ∃ C D,exceptions ps=[C,D] ∧ first s k C ∧ last s k D ∧ Poly.sides C=5)
    (b : ∃ C D,exceptions qs=[C,D] ∧ first s k C ∧ last s k D ∧ Poly.sides C=5)
    (g : EqualGrid s p ps) (h : Poly.SameLayout ps qs) (d : Int) :
    Equivalent (Split20.side p) (extract s k d ps) (extract s k d qs) := by
  rcases reduce l u a b g h with z|z
  · exact .perm ((z.filter (central k)).map (read d s))
  have v : (extract s k d (ps.map swapZ)).Perm (extract s k d qs) :=
    (z.filter (central k)).map (read d s)
  rw [flipRead] at v
  exact .trans (.flip _) (.perm v)
end Fit20
