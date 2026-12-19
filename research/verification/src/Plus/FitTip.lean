import Plus.FitCover
open Contact Rect
namespace Fit20
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {p m n : Nat} {d s k i j a b : Int} {e v : Box} {xs ys zs : List Box}
  {q C D : Poly.Box} {ps : List Poly.Box} {X Y x y h w : Rat}
open Split20 Poly.Edge
variable {g : I} {top : Bool} {idx : choices m}


/-- Each column has a terminal corner and every earlier tile misses
the open square of side two at that corner. -/
def strip (a X Y : Rat) (e : Box) :=
  Split20.inside X Y e ∧ (2≤e.l ∨ 2≤e.b) ∧ e.w*e.h=a
def tip (a X Y : Rat) (e : Box) :=
  Split20.inside X Y e ∧ e.l=0 ∧ e.b=0 ∧ 2<e.w ∧ 2<e.h ∧ e.w*e.h=a+2

theorem separateTip (g : Column x 2 n X Y xs) (a : X≤w) (b : Y≤w) (k : 2*w<x+2) :
    ∃ ys e,xs=ys++[e] ∧ (∀ v∈ys,strip x X Y v) ∧ tip x X Y e := by
  induction g with
  | cap X Y u v f =>
    have j := Rat.mul_le_mul_of_nonneg_left a (by decide : (0:Rat)≤2)
    have i := Rat.mul_le_mul_of_nonneg_left b (by decide : (0:Rat)≤2)
    have h1 : 2<X := Peel.small v (by grind)
    have h2 : 2<Y := Peel.small u (by grind)
    refine ⟨[],⟨0,X,0,Y⟩,rfl,by simp,?_⟩
    simp only [tip,Split20.inside,Box.w,Box.h];grind
  | @cut X Y Z n xs u v f tail ih =>
    obtain ⟨ys,e,h,l,r⟩ := ih (by grind) a
    have z : 2<Z := by simp only [tip,Split20.inside,Box.w] at r;grind
    refine ⟨⟨0,X,Z,Y⟩::ys.map Box.flip,e.flip,by simp [h],?_,?_⟩
    · intro d m
      rcases List.mem_cons.mp m with rfl|m
      · simp only [strip,Split20.inside,Box.w,Box.h];grind
      obtain ⟨d1,m1,rfl⟩ := List.mem_map.mp m
      have := l _ m1
      simp only [strip,Split20.inside,Box.w,Box.h,Box.flip] at this ⊢;grind
    simp only [tip,Split20.inside,Box.w,Box.h,Box.flip] at r ⊢;grind

def normal (S a : Rat) (e : Box) :=
  Split20.inside S S e ∧ e.t-e.l≤S-2 ∧ e.r-e.b≤S-2 ∧ e.w*e.h=a

def upper (S a : Rat) (e : Box) :=
  Split20.inside S S e ∧ e.l=0 ∧ e.t=S ∧ 2<e.w ∧ 2<e.h ∧ e.r-e.b≤S-2 ∧ e.w*e.h=a+2

def lower (S a : Rat) (e : Box) :=
  Split20.inside S S e ∧ e.b=0 ∧ e.r=S ∧ 2<e.w ∧ 2<e.h ∧ e.t-e.l≤S-2 ∧ e.w*e.h=a+2

structure Core (p m : Nat) (zs : List Box) : Prop where
  len : zs.length=m+2
  fill : cover zs (side p) (side p)
  tips : ∃ xs ys e v,zs=xs++[e]++(ys++[v]) ∧
    (∀ d∈xs++ys,normal (side p) (amount p) d) ∧
    upper (side p) (amount p) e ∧ lower (side p) (amount p) v

theorem core (r : p=3*m+2) (l : 3≤m) (o : m%2=1) (H : Split20.Built p idx xs ys) :
    Core p m (join (side p) xs ys) := by
  obtain ⟨a,b,k,_⟩ := scales r l
  have big : 2<amount p := by
    have f := Rat.natCast_lt_natCast.mpr (show 2<p by omega)
    rw [show ((2:Nat):Rat)=2 by decide] at f
    unfold amount;grind
  have w := H.sum
  have j := H.first.pos;have t := H.second.pos
  have v : 2<width p (left idx) := Peel.small b (by have := H.wide;grind)
  have u : 2<width p (right idx) := Peel.small b (by have := H.tall;grind)
  refine ⟨?_,H.fill,?_⟩
  · simp only [join,List.length_append,List.length_map,H.first.boxes.1,H.second.boxes.1]
    exact (ranges o idx).2.2.2.2.2.2
  obtain ⟨us,e,he,hu,hc⟩ := separateTip H.first (by grind) (by grind) k
  obtain ⟨vs,d,hd,hv,hb⟩ := separateTip H.second (by grind) (by grind) k
  refine ⟨us.map (reflectY (side p)),vs.map (reflectX (side p)),reflectY (side p) e,reflectX (side p) d,
    by simp [join,he,hd],?_,?_,?_⟩
  · intro q f
    rcases List.mem_append.mp f with f|f
    · obtain ⟨q1,f1,rfl⟩ := List.mem_map.mp f
      have := hu _ f1
      simp only [strip,normal,Split20.inside,Box.w,Box.h,reflectY] at this ⊢;grind
    obtain ⟨q1,f1,rfl⟩ := List.mem_map.mp f
    have := hv _ f1
    simp only [strip,normal,Split20.inside,Box.w,Box.h,reflectX] at this ⊢;grind
  · simp only [upper,tip,Split20.inside,Box.w,Box.h,reflectY] at hc ⊢;grind
  simp only [lower,tip,Split20.inside,Box.w,Box.h,reflectX] at hb ⊢;grind
end Fit20
