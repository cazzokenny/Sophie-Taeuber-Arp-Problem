import Plus.MissingBound
open Poly Lean.Grind
namespace Shapes10
attribute [local instance] Semiring.natCast
set_option maxHeartbeats 1300000

/-- Six lengths, starting at the lower diagonal and reading cyclically. -/
structure Rim (R : Type) where
  u : R
  i : R
  l : R
  v : R
  k : R
  j : R
deriving Repr

def edges (p : Box) : Rim Nat :=
  ⟨(p.e-p.a-p.c).toNat,(p.b+p.c-p.e).toNat,(p.f-p.b-p.c).toNat,
   (p.b+p.d-p.f).toNat,(p.f-p.a-p.d).toNat,(p.a+p.d-p.e).toNat⟩
def box (r : Rim Nat) : Box :=
  ⟨0,↑r.u+↑r.i,0,↑r.u+↑r.j,r.u,(r.u:Int)+r.i+r.l⟩

variable {R : Type}
def Rim.spin (r : Rim R) : Rim R := ⟨r.j,r.u,r.i,r.l,r.v,r.k⟩
def Rim.flip (r : Rim R) : Rim R := ⟨r.u,r.j,r.k,r.v,r.l,r.i⟩

inductive Same : Rim R → Rim R → Prop where
  | refl (r) : Same r r
  | spin (r) : Same r r.spin
  | flip (r) : Same r r.flip
  | symm {r s} : Same r s → Same s r
  | trans {r s t} : Same r s → Same s t → Same r t

variable [CommSemiring R]
def image (r : Rim Nat) : Rim R := ⟨r.u,r.i,r.l,r.v,r.k,r.j⟩
def Integral (r : Rim R) := ∃ t : Rim Nat, image t=r
def Gap (r : Rim R) := r.u=0 ∨ r.i=0 ∨ r.l=0 ∨ r.v=0 ∨ r.k=0 ∨ r.j=0
def Tile (A : Nat) (r : Rim R) :=
  r.u+r.i=r.v+r.k ∧ r.u+r.j=r.v+r.l ∧
  r.u+r.i≠0 ∧ r.u+r.j≠0 ∧ r.i+r.l≠0 ∧
  (↑(2:Nat):R)*A+r.u*r.u+r.v*r.v=↑(2:Nat)*(r.u+r.i)*(r.u+r.j)

theorem edgeCong {p q : Box} (c : Cong p q) : Same (image (R:=R) (edges p)) (image (edges q)) := by
  induction c with
  | refl => exact .refl _
  | move p x y =>
    have e : edges (move p x y)=edges p := by simp only [edges,move,Rim.mk.injEq];omega
    rw [e];exact .refl _
  | turn p =>
    have e : edges (turn p)=(edges p).spin := by simp only [edges,turn,Rim.spin,Rim.mk.injEq];omega
    rw [e];exact .spin (image (edges p))
  | mirror p =>
    have e : edges (mirror p)=(edges p).flip := by simp only [edges,mirror,Rim.flip,Rim.mk.injEq];omega
    rw [e];exact .flip (image (edges p))
  | symm _ u => exact .symm u
  | trans _ _ u v => exact u.trans v

variable [IsCharP R 0] {A N : Nat} {r : Rim R}

theorem integralTile (h : Tile A r) (z : Gap r) (d : Integral r) :
    ∃ p, p.ok ∧ Absent p ∧ p.area=2*(A:Int) ∧ image (edges p)=r := by
  obtain ⟨t,rfl⟩ := d
  have add {a b c d : Nat} (f : (a:R)+b=c+(d:R)) : a+b=c+d := by
    rw [←Semiring.natCast_add,←Semiring.natCast_add,IsCharP.natCast_ext_iff 0] at f
    simpa using f
  have nz {a b : Nat} (f : (a:R)+b≠0) : 0<a+b := by
    rw [←Semiring.natCast_add,Ne,IsCharP.natCast_eq_zero_iff 0,Nat.mod_zero] at f
    omega
  obtain ⟨e,f,l,j,k,w⟩ := h
  have b := add e;have c := add f
  have m := nz l;have n := nz j;have a := nz k
  have y : 2*A+t.u*t.u+t.v*t.v=2*(t.u+t.i)*(t.u+t.j) := by
    have q := (IsCharP.natCast_ext_iff (α:=R) 0 (x:=2*A+t.u*t.u+t.v*t.v)
      (y:=2*(t.u+t.i)*(t.u+t.j))).mp (by
       simp only [Semiring.natCast_add,Semiring.natCast_mul];exact w)
    simpa using q
  simp only [Gap,image,IsCharP.natCast_eq_zero_iff 0,Nat.mod_zero] at z
  refine ⟨box t,?_,?_,?_,?_⟩
  · simp only [Box.ok,box];omega
  · simp only [Absent,box];omega
  · have g := congrArg (fun x : Nat => (x:Int)) y
    simp only [Int.natCast_add,Int.natCast_mul] at g
    simp only [Box.area,box]
    have vv : (t.u:Int)+t.i+(t.u+t.j)-(t.u+t.i+t.l)=t.v := by omega
    rw [vv];grind
  · have g : edges (box t)=t := by
      cases t
      simp only [edges,box,Rim.mk.injEq] at *
      omega
    rw [g]
end Shapes10
