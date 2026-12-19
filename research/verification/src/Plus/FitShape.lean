import Plus.FitTip
open Contact Rect
namespace Fit20
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {p m n : Nat} {d s k i j a b : Int} {e v : Box} {xs ys zs : List Box}
  {q C D : Poly.Box} {ps : List Poly.Box} {X Y x y : Rat}
open Split20 Poly.Edge
variable {g : I} {top : Bool} {idx : choices m}

open Poly (Z)
def I.w (g : I) := g.r-g.l
def I.h (g : I) := g.t-g.b

def form (q : Poly.Box) (g : I) (k : Int) :=
  (Poly.X q=g.w ∧ Poly.Y q=g.h ∧ Z q=g.w+g.h-k) ∨
  (Poly.X q=g.w+g.h-k ∧ Poly.Y q=g.h ∧ Z q=g.w) ∨
  (Poly.X q=g.w ∧ Poly.Y q=g.w+g.h-k ∧ Z q=g.h)

def cut (q : Poly.Box) (g : I) (k : Int) :=
  q.ok ∧ k<g.w ∧ k<g.h ∧ form q g k ∧ q.area=2*g.w*g.h-k^2

theorem key (u : 0<d) (v : scaled d e g) (z : Peel.sc d x k) (r : cut q g k) :
    Peel.key d q=Peel.shape e.w e.h x := by
  have l := v.2.1.sub v.1
  have h := v.2.2.2.sub v.2.2.1
  have c := Peel.keyTile (x:=e.w) (y:=e.h) (a:=g.w) (b:=g.h) u l h z r.2.1 r.2.2.1
  have a : Peel.hi q=Peel.hi (Peel.tile g.w g.h k) ∧ Peel.lo q=Peel.lo (Peel.tile g.w g.h k) ∧
      Peel.dim q=Peel.dim (Peel.tile g.w g.h k) := by
    obtain ⟨_,i,j,f,_⟩ := r
    simp only [Peel.hi,Peel.lo,Peel.dim,Peel.tile,form,Poly.X,Poly.Y,Z] at f ⊢;omega
  rw [←c];unfold Peel.key;rw [a.1,a.2.1,a.2.2]

theorem plain (v : cut q g 0) : para q := by
  have f := v.2.2.2.1
  unfold para;unfold form at f;omega

theorem armForm (s k : Int) (top : Bool) (h : g.l<g.r) (v : g.b<g.t) :
    cut (arm s k top g) g 0 := by
  cases top <;> simp only [arm,if_true,Bool.false_eq_true,if_false,cut,Poly.Box.ok,form,
    Poly.X,Poly.Y,Z,I.w,I.h,Poly.Box.area] <;> grind

theorem midForm (l : g.l<g.r) (v : g.b<g.t) (a : g.t-g.l≤s) (b : g.r-g.b≤s) :
    cut (mid s g) g 0 := by
  simp only [mid,Int.max_eq_right (show -s≤g.b-g.r by omega),Int.min_eq_right a,
    cut,Poly.Box.ok,form,Poly.X,Poly.Y,Z,I.w,I.h,Poly.Box.area]
  exact ⟨by omega,by omega,by omega,by omega,by grind⟩

def northEnd (s k : Int) (q : Poly.Box) :=
  q.e=q.b+q.c ∧ q.f=q.a+q.d+k ∧ q.d=s
def southEnd (s k : Int) (q : Poly.Box) :=
  q.f=q.a+q.d ∧ q.e=q.b+q.c-k ∧ q.c= -s

theorem northForm (u : 0<k) (w : k<g.w) (h : k<g.h) (l : g.l=0) (t : g.t=s+k) (v : g.r-g.b≤s) :
    cut (mid s g) g k ∧ northEnd s k (mid s g) := by
  unfold I.w at w;unfold I.h at h
  simp only [mid,Int.max_eq_right (show -s≤g.b-g.r by omega),Int.min_eq_left (show s≤g.t-g.l by omega),
    cut,Poly.Box.ok,form,Poly.X,Poly.Y,Z,I.w,I.h,Poly.Box.area,northEnd]
  grind

theorem southForm (u : 0<k) (w : k<g.w) (h : k<g.h) (l : g.b=0) (t : g.r=s+k) (v : g.t-g.l≤s) :
    cut (mid s g) g k ∧ southEnd s k (mid s g) := by
  unfold I.w at w;unfold I.h at h
  simp only [mid,Int.max_eq_left (show g.b-g.r≤ -s by omega),Int.min_eq_right v,
    cut,Poly.Box.ok,form,Poly.X,Poly.Y,Z,I.w,I.h,Poly.Box.area,southEnd]
  grind

theorem five (u : 0<k) (c : cut q g k) (v : northEnd s k q ∨ southEnd s k q) :
    ¬para q ∧ Poly.sides q=5 := by
  obtain ⟨o,h,w,f,a⟩ := c
  rw [Cut20.countBits]
  simp only [northEnd,southEnd,para,form,Poly.Box.ok,Poly.X,Poly.Y,Z] at v f o ⊢
  constructor
  · omega
  unfold Cut20.bit
  grind
end Fit20
