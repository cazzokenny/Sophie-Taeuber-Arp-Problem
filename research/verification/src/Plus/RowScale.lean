import Plus.MissingSide
open Poly Shapes10
namespace Rows35
set_option maxHeartbeats 1500000

/-- A pentagon in the coordinates of a marked side. The cut
    has length c. The completed parallelogram has sides b and h. -/
structure Piece where
  b : Nat
  h : Nat
  c : Nat
deriving DecidableEq, Repr

def Piece.lo (t : Piece) := min t.b t.h
def Piece.hi (t : Piece) := max t.b t.h
def shape (t : Piece) := Frame t.b t.h t.c
def Q (p M D : Nat) := 3*(p^D*M)^2
def H (p M D : Nat) := 6*M^2*p^(2*D-1)
def Depth (p e D : Nat) (t : Piece) := ∃ j, AtPower p t.c j ∧ e≤D+j
def Half (p e D : Nat) (t : Piece) (u : Nat) := p^D*t.c=p^e*(2*u)
structure Fits (p L : Nat) (t : Piece) : Prop where
  pos : 0<t.c
  base : t.c<t.b
  height : t.c<t.h
  first : t.b≤2*L
  second : t.h≤2*L
  area : 2*p*(t.b*t.h)=6*L^2+p*t.c^2

variable {p L e D M u v : Nat} {x y : Piece}

theorem bounds (g : Fits p L x) : x.c<x.lo ∧ x.lo≤x.hi ∧ x.hi≤2*L ∧
    x.lo*x.hi=x.b*x.h := by
  obtain ⟨_,i,j,f,h,_⟩ := g
  unfold Piece.lo Piece.hi
  refine ⟨by omega,by omega,by omega,?_⟩
  by_cases t : x.b≤x.h
  · rw [Nat.min_eq_left t,Nat.max_eq_right t]
  rw [Nat.min_eq_right (by omega : x.h≤x.b),Nat.max_eq_left (by omega : x.h≤x.b),Nat.mul_comm]

theorem halfExists (hp : IsPrime p) (big : 11≤p) (f : Fits p L x)
    (d : Depth p e D x) : ∃ u, 0<u ∧ Half p e D x u := by
  have pp : 0<p := by omega
  have odd : ¬p∣2 := fun w => by have := Nat.le_of_dvd (by decide : 0<2) w;omega
  have cp := (Junction.cop hp odd).symm
  have cc : 2∣p*x.c^2 := by
    have a := f.area
    exact ⟨p*(x.b*x.h)-3*L^2,by rw [Nat.mul_assoc 2] at a;omega⟩
  have cut : 2∣x.c := by
    have l := cp.dvd_of_dvd_mul_left cc
    rw [Nat.pow_two] at l
    by_cases b : 2∣x.c
    · exact b
    exact (Junction.cop (by exact ⟨by decide,fun k a b => by omega⟩ : IsPrime 2) b).dvd_of_dvd_mul_left l
  obtain ⟨j,h,g⟩ := d
  obtain ⟨w,eq⟩ := Nat.dvd_trans (Nat.pow_dvd_pow p g) (h.lift D).divides
  have z : 2∣p^e*w := by rw [←eq];exact Nat.dvd_mul_left_of_dvd cut _
  obtain ⟨u,rfl⟩ := (cp.pow_right e).dvd_of_dvd_mul_left z
  have l := Nat.mul_pos (Nat.pow_pos pp (n:=D)) f.pos
  refine ⟨u,?_,eq⟩
  by_cases b : u=0
  · subst u;simp [eq] at l
  omega

theorem product (f : Fits p (p^e*M) x) (g : Half p e D x u) :
    p^(2*D)*(p*(x.b*x.h))=p^(2*e)*(Q p M D+2*p*u^2) := by
  have a := congrArg (fun k => (p^D)^2*k) f.area
  have b := congrArg (fun k => p*k^2) g
  rw [Nat.mul_comm 2 D,Nat.mul_comm 2 e,Nat.pow_mul,Nat.pow_mul]
  unfold Q
  grind

theorem lowCut (hp : IsPrime p) (f : Fits p (p^e*M) x) (g : Half p e D x u) :
    2*p*u^2<Q p M D := by
  have pp : 0<p := Nat.lt_trans Nat.zero_lt_one hp.1
  have l := Nat.mul_lt_mul_of_lt_of_le f.base (Nat.le_of_lt f.height) (Nat.lt_trans f.pos f.height)
  have a := Nat.mul_lt_mul_of_pos_left l (Nat.mul_pos (Nat.pow_pos pp (n:=2*D)) pp)
  rw [Nat.mul_assoc,Nat.mul_assoc,product f g] at a
  have w : p^(2*D)*(p*(x.c*x.c))=p^(2*e)*(4*p*u^2) := by
    rw [Nat.mul_comm 2 D,Nat.mul_comm 2 e,Nat.pow_mul,Nat.pow_mul]
    have b := congrArg (fun k => p*k^2) g
    grind
  rw [w] at a
  have hh := Nat.lt_of_mul_lt_mul_left a
  grind

theorem halfUnique (hp : IsPrime p) (a : Half p e D x u) (b : Half p e D y u) : x.c=y.c :=
  Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (Nat.lt_trans Nat.zero_lt_one hp.1)) (a.trans b.symm)
end Rows35
