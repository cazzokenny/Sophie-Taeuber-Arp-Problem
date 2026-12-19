import Plus.TwinLocal
open Poly Poly.Edge Contact Fork
namespace Two20
set_option maxHeartbeats 3400000
set_option linter.unusedSectionVars false
variable {p : Nat} {x y z a b c d : Rat}

inductive Axis | x | y | z
deriving DecidableEq,Repr
def nxt : Axis → Axis | .x => .y | .y => .z | .z => .x
def prev : Axis → Axis | .x => .z | .y => .x | .z => .y
structure Row where
  lo : Rat
  hi : Rat
  u : Rat
  v : Rat
def Row.h (s : Row) := s.hi-s.lo
def score (w : Rat → Rat) (s : Row) := w s.hi*(s.u+s.v)-w s.lo*(s.u-s.v)
abbrev Figure := Axis → Row
structure Good (p : Nat) (F : Figure) : Prop where
  span : ∀ i,(F i).h=(F (nxt i)).u+(F (prev i)).u
  pos : ∀ i,0<(F i).h
  fit : ∀ i,-1≤(F i).lo ∧ (F i).hi≤1
  lengths : ∀ i, -(F i).u≤(F i).v ∧ (F i).v≤(F i).u
  limit : ∀ i,-(F i).h≤2*(F i).v ∧ 2*(F i).v≤(F i).h
  area : ∀ i,(p:Rat)*((F i).u*(F i).h+(F (nxt i)).u*(F (prev i)).u-(F i).v^2)=3

def slab (p : Nat) (s : Row) := s.v=0 ∧ (p:Rat)*(s.u*s.h)=3
def Bank (p : Nat) (s t : Row) :=
  ∃ L : List Row, (∀ z∈L,slab p z) ∧ ∀ w : Rat → Rat,
    score w s+score w t+total L (score w)=w 1-w (-1)
def Balance (p : Nat) (F H : Figure) := ∀ i, Bank p (F i) (H i)
def mildFigure (p : Nat) (F : Figure) := ∀ i,O p (F i).v

variable {F H : Figure} {s t : Row} {i : Axis}

theorem Bank.symm (b : Bank p s t) : Bank p t s := by
  obtain ⟨L,u,w⟩ := b;exact ⟨L,u,fun z => by rw [Rat.add_comm (score z t),w]⟩

theorem slab.nz (u : slab p s) : s.h≠0 := by
  have := u.2;intro v;rw [v] at this;grind
theorem slab.ident (u : slab p s) : (p:Rat)*s.u=3*s.h⁻¹ := by
  calc
    _ = (p:Rat)*s.u*(s.h*s.h⁻¹) := by rw [Rat.mul_inv_cancel _ u.nz];grind
    _ = _ := by rw [show (p:Rat)*s.u*(s.h*s.h⁻¹)=p*(s.u*s.h)*s.h⁻¹ by grind,u.2]

theorem lowerScore (_u : 0≤x) (v : -x≤y) (w : y≤x)
    (k : -1≤a) (e : b≤1) (_q : 0<b-a)
    (ar : x*(b-a)+c*d-y^2 < (1:Rat)/2) (m : b-a=c+d) (t : -(b-a)≤2*y) (t' : 2*y≤b-a) :
    2*(x*(b-a)+c*d-y^2)-1 < 2*(b*(x+y)-a*(x-y)) := by
  by_cases r : 1≤b-a
  · have := Rat.mul_nonneg (show 0≤x+y by grind) (show 0≤b by grind)
    have := Rat.mul_nonneg (show 0≤x-y by grind) (show 0≤ -a by grind)
    grind
  have := Rat.mul_pos (show 0<1-(b-a) by grind) (show 0<1-(b-a) by grind)
  have g : 0≤(c-d)^2 := by
    by_cases q : 0≤c-d
    · have := Rat.mul_nonneg q q;grind
    have := Rat.mul_nonneg (show 0≤d-c by grind) (show 0≤d-c by grind);grind
  have r0 : c=b-a-d := by grind
  subst c
  by_cases s : 0≤y
  · have := Rat.mul_nonneg s (show 0≤a+1 by grind)
    have := Rat.mul_nonneg (show 0≤b-a-2*y by grind) (show 0≤4-3*(b-a)-2*y by grind)
    grind
  have := Rat.mul_nonneg (show 0≤ -y by grind) (show 0≤1-b by grind)
  have := Rat.mul_nonneg (show 0≤b-a+2*y by grind) (show 0≤4-3*(b-a)+2*y by grind)
  grind

theorem scoreLimit (l : Large p) (g : Good p F) (i : Axis) :
    6-(p:Rat)<2*p*score id (F i) := by
  let r := F i
  let b := (F (nxt i)).u
  let c := (F (prev i)).u
  have u : (p:Rat)*(r.u*r.h+b*c-r.v^2)=3 := g.area i
  have h : r.u*r.h+b*c-r.v^2<(1:Rat)/2 := by
    by_cases t : r.u*r.h+b*c-r.v^2<(1:Rat)/2
    · exact t
    have := Rat.mul_le_mul_of_nonneg_left (show (1:Rat)/2≤r.u*r.h+b*c-r.v^2 by grind)
      (show 0≤(p:Rat) by have := l.pos;grind)
    have := l.big;grind
  have a := g.lengths i
  have k := lowerScore (x:=r.u) (by unfold r;grind) a.1 a.2 (g.fit i).1 (g.fit i).2
    (g.pos i) h (g.span i) (g.limit i).1 (g.limit i).2
  have v := Rat.mul_lt_mul_of_pos_left k l.pos
  simp only [score,id,Row.h,r,b,c] at v u ⊢
  grind

theorem countBound (l : Large p) (g : Good p F) (d : Good p H) (i : Axis) (L : List Row)
    (a : ∀ z∈L,slab p z)
    (e : score id (F i)+score id (H i)+total L (score id)=2) : L.length+2<p := by
  have u (T : List Row) (k : ∀ z∈T,slab p z) :
      (p:Rat)*total T (score id)=3*T.length := by
    induction T with
    | nil => simp [nil]
    | cons z T ih =>
      rw [List.forall_mem_cons] at k
      have h := ih k.2;obtain ⟨x,y⟩ := k.1
      rw [cons,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]
      simp only [score,id,x,Row.h] at h y ⊢;grind
  have := u L a
  have := scoreLimit l g i
  have := scoreLimit l d i
  have a1 := congrArg (fun z : Rat => (p:Rat)*z) e
  dsimp only at a1
  apply Rat.natCast_lt_natCast.mp
  rw [Rat.natCast_add,Rat.natCast_ofNat];grind
end Two20
