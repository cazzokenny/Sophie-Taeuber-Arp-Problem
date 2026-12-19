import Plus.NarScale
open Poly Peel
namespace Narrow
set_option maxHeartbeats 2000000
variable {p : Nat} {k R W L r w m a b i : Int}

def dim (D x : Int) : Rat := (x:Rat)/D

theorem restore {D : Int} (p : 0<D) (x : Int) : dim D x*D=x := by
  have h := Rat.intCast_lt_intCast.mpr p
  exact Rat.div_mul_cancel (by grind)

theorem dimOrder {D : Int} (p : 0<D) (h : a<b) : dim D a<dim D b := by
  have l := Rat.intCast_lt_intCast.mpr p
  apply small (show (0:Rat)<D by grind)
  rw [restore p,restore p];exact Rat.intCast_lt_intCast.mpr h

theorem dimPos {D : Int} (p : 0<D) (h : 0<a) : 0<dim D a := by
  have l := Rat.intCast_lt_intCast.mpr p
  have q := Rat.intCast_lt_intCast.mpr h
  apply small (show (0:Rat)<D by grind)
  rw [restore p];grind

theorem asNat {x : Int} (h : 0<x) : (x.toNat:Rat)=x := by
  rw [←Rat.intCast_natCast,Int.toNat_of_nonneg (by omega)]

theorem Frame.side (s : Frame p k R W L) : 0<4*R*(p:Int) :=
  Int.mul_pos (show 0<4*R by have := s.rpos;omega) (show 0<(p:Int) by have := s.large;omega)

theorem Frame.normal (s : Frame p k R W L) :
    Width p (12*k).toNat (dim (4*R*p) W) := by
  have l := s.side
  have v := Rat.intCast_lt_intCast.mpr l
  have q := s.kpos
  unfold Width
  rw [asNat (by omega)]
  apply canc (show (0:Rat)<↑(4*R*(p:Int):Int) by grind)
  rw [Rat.mul_assoc,restore l,s.width]
  simp only [Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_natCast];grind

theorem Frame.normalArea (s : Frame p k R W L) (t : 0<m)
    (e : W*(2*r-W)=2*m*(L*p)) :
    Long p (12*k).toNat m.toNat (dim (4*R*p) r) := by
  have l := s.side
  have v := Rat.intCast_lt_intCast.mpr l
  have q := s.kpos
  have r1 := s.rpos
  rw [s.width,s.area] at e
  have f : 2*(p:Int)*(12*k)*r=((12*k)^2+6*p*m)*(4*R*p) :=
    Int.eq_of_mul_eq_mul_left (show 4*R≠0 by omega) (by
      have y := congrArg (fun x : Int => x*p) e;dsimp only at y;grind)
  unfold Long
  rw [asNat (by omega),asNat t]
  apply canc (show (0:Rat)<↑(4*R*(p:Int):Int) by grind)
  rw [Rat.mul_assoc _ (dim _ _),restore l]
  have g := congrArg (fun x : Int => (x:Rat)) f
  simp only [Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_natCast,Rat.intCast_pow,
    Rat.intCast_add] at g ⊢
  exact g

theorem Frame.normProduct (s : Frame p k R W L) (u : 0<i) (e : a*b=i*(L*p)) :
    p*dim (4*R*p) a*dim (4*R*p) b=3*(i.toNat:Rat) := by
  have l := s.side
  have v := Rat.intCast_lt_intCast.mpr l
  have h : (0:Rat)<↑(4*R*(p:Int):Int) := by grind
  rw [asNat u]
  apply canc h;apply canc h
  rw [Rat.mul_assoc _ (dim _ b),restore l,
    show p*dim (4*R*p) a*b*↑(4*R*(p:Int):Int)=(p:Rat)*b*(dim (4*R*p) a*↑(4*R*(p:Int):Int)) by grind,
    restore l]
  rw [s.area] at e
  have g := congrArg (fun x : Int => (x:Rat)) e
  simp only [Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_natCast,Rat.intCast_pow] at g ⊢
  grind
end Narrow
