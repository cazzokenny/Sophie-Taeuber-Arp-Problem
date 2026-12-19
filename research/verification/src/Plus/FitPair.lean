import Plus.FitRead
open Contact hiding side
open Rect
namespace Fit20
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {p m n : Nat} {d s k i j a b : Int} {e v : Box} {xs ys zs : List Box}
  {q C D : Poly.Box} {ps : List Poly.Box} {X Y x y h w : Rat}
open Split20 Poly.Edge
variable {g : I} {top : Bool} {idx : choices m}

/-- Exact multiplicity in the actual polygon list. Two last elements
are removed, one from each arm. Every other pair of representatives
is noncongruent, including the two mates that were kept. -/
def Twice (p : Nat) (ps : List Poly.Box) :=
  ∃ l r A B C D,ps=l++[A,B]++(r++[C,D]) ∧ Poly.Cong A B ∧ Poly.Cong C D ∧
    (l++[A]++(r++[C])).length=p-2 ∧
    (l++[A]++(r++[C])).Pairwise (fun u v => ¬Poly.Cong u v)

theorem moveArm (g h : I) (s k : Int) (top : Bool) (a : g.w=h.w) (b : g.h=h.h) :
    Poly.Cong (arm s k top g) (arm s k top h) := by
  let q := arm s k top g
  let u := arm s k top h
  have i : Poly.move q (u.a-q.a) (u.c-q.c)=u := by
    cases top <;> simp [Poly.move,q,u,arm,Poly.Box.mk.injEq] <;> unfold I.w at a <;> unfold I.h at b <;> omega
  have t := Poly.Cong.move q (u.a-q.a) (u.c-q.c)
  rw [i] at t;exact t

theorem armPair (hp : Poly.IsPrime p) (r : p=3*m+2) (z : Square m xs)
    (a : e∈xs) (b : v∈xs) (f : armMatch p m e v)
    (c : clear d (panels p m xs)) (s k : Int) (top : Bool) :
    Poly.Cong (arm s k top (grid d (stretch p m e))) (arm s k top (grid d (stretch p m v))) := by
  have t := orderedMatch hp r z a b f
  simp only [Rect.Slope.shape,Prod.mk.injEq] at t
  obtain ⟨l1,r1,b1,t1⟩ := c _ (List.mem_map_of_mem a)
  obtain ⟨l2,r2,b2,t2⟩ := c _ (List.mem_map_of_mem b)
  apply moveArm
  · apply Rat.intCast_inj.mp
    have i := r1.sub l1;have j := r2.sub l2
    unfold Peel.sc at i j
    unfold I.w;rw [i,j]
    change (stretch p m e).w*d=(stretch p m v).w*d
    simp only [(dims _ _ _).1,physical,t.1]
  apply Rat.intCast_inj.mp
  have i := t1.sub b1;have j := t2.sub b2
  unfold Peel.sc at i j
  unfold I.h;rw [i,j]
  change (stretch p m e).h*d=(stretch p m v).h*d
  simp only [(dims _ _ _).2,physical,t.2]

theorem remove {l : List Poly.Box} (hp : Poly.IsPrime p) (r : p=3*m+2) (z : Square m xs)
    (c : clear d (panels p m xs)) (a : endPair p m xs)
    (f : l=paint d (arm s k top) (panels p m xs)) :
    ∃ vs A B,l=vs++[A,B] ∧ Poly.Cong A B ∧
      paint d (arm s k top) (panels p m xs.dropLast)=vs++[A] ∧
      panels p m xs.dropLast ⊆ panels p m xs := by
  have i : panels p m xs.dropLast ⊆ panels p m xs :=
    List.map_subset _ (List.dropLast_sublist _).subset
  obtain ⟨ys,e,v,t,y⟩ := a
  have j := armPair hp r z (e:=e) (v:=v) (by simp [t]) (by simp [t]) y c s k top
  refine ⟨paint d (arm s k top) (panels p m ys),_,_,?_,j,?_,i⟩
  · simp [f,t,paint,panels]
  rw [t,List.dropLast_append_of_ne_nil (by simp)]
  simp [panels,paint]

theorem keep {us vs : List Box} (u : us⊆xs) (v : vs⊆ys) (g : Tracked p d s zs (paint d (mid s) zs))
    (a : ∀ e∈xs,measured p d s e (arm s k true (grid d e)))
    (b : ∀ e∈ys,measured p d s e (arm s k false (grid d e)))
    (j : (zs++(us++vs)).Pairwise unequal) :
    (layout s k d us vs zs).Pairwise (fun x y => ¬Poly.Cong x y) :=
  (g.add ((record _ (fun _ t => a _ (u t))).add (record _ (fun _ t => b _ (v t))))).distinct j
end Fit20
