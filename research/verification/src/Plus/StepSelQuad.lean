import Plus.StepSelHom
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000


structure Quad {R : Type} (a : R) where
  x : R
  y : R

namespace Quad
variable {R S : Type} [CommRing R] [CommRing S] {a : R}

instance : Add (Quad a) := ⟨fun p q => ⟨p.x+q.x,p.y+q.y⟩⟩
instance : Neg (Quad a) := ⟨fun p => ⟨-p.x,-p.y⟩⟩
instance : Mul (Quad a) := ⟨fun p q => ⟨p.x*q.x+a*(p.y*q.y),p.y*q.x+p.x*q.y⟩⟩
instance : IntCast (Quad a) := ⟨fun n => ⟨n,0⟩⟩

omit [CommRing R] in
theorem ext {p q : Quad a} (x : p.x=q.x) (y : p.y=q.y) : p=q := by
  cases p;cases q;congr

theorem ax (p q : Quad a) : (p+q).x=p.x+q.x := rfl
theorem ay (p q : Quad a) : (p+q).y=p.y+q.y := rfl
theorem mx (p q : Quad a) : (p*q).x=p.x*q.x+a*(p.y*q.y) := rfl
theorem my (p q : Quad a) : (p*q).y=p.y*q.x+p.x*q.y := rfl
theorem nx (p : Quad a) : (-p).x= -p.x := rfl
theorem ny (p : Quad a) : (-p).y= -p.y := rfl
theorem cx (n : Int) : (n:Quad a).x=(n:R) := rfl
theorem cy (n : Int) : (n:Quad a).y=0 := rfl

instance : CommRing (Quad a) := by
  apply makeRing <;> intros <;> apply ext <;> simp only [ax,ay,mx,my,nx,ny,cx,cy] <;> grind

def base (a : R) : Hom R (Quad a) where
  f x := ⟨x,0⟩
  add := by intro x y;apply ext <;> simp only [ax,ay] <;> grind
  mul := by intro x y;apply ext <;> simp only [mx,my] <;> grind
  one := by apply ext;· change (1:R)=((1:Int):R);grind
            rfl

def gen (a : R) : Quad a := ⟨0,1⟩
theorem square (a : R) : gen a*gen a=(base a).f a := by
  apply ext <;> simp only [mx,my,gen,base] <;> grind

theorem basis (p : Quad a) : p=(base a).f p.x+(base a).f p.y*gen a := by
  apply ext <;> simp only [ax,ay,mx,my,base,gen] <;> grind

def lift (h : Hom R S) (v : S) (e : v*v=h.f a) : Hom (Quad a) S where
  f p := h.f p.x+h.f p.y*v
  add := by intro x y;rw [ax,ay,h.add,h.add];grind
  mul := by intro x y;simp only [mx,my,h.add,h.mul];rw [←e];grind
  one := by rw [←(base a).one];change h.f 1+h.f 0*v=1;rw [h.one,h.zero];grind

theorem liftBase (h : Hom R S) {v : S} (e : v*v=h.f a) (x : R) :
    (lift h v e).f ((base a).f x)=h.f x := by
  change h.f x+h.f 0*v=h.f x;rw [h.zero];grind

theorem liftGen (h : Hom R S) {v : S} (e : v*v=h.f a) :
    (lift h v e).f (gen a)=v := by
  change h.f 0+h.f 1*v=v;rw [h.zero,h.one];grind

def bar (a : R) : Hom (Quad a) (Quad a) where
  f p := ⟨p.x,-p.y⟩
  add := by intro x y;apply ext <;> simp only [ax,ay] <;> grind
  mul := by intro x y;apply ext <;> simp only [mx,my] <;> grind
  one := by apply ext;· rfl
            change -(0:R)=0;grind
end Quad
end Sel05
