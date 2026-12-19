import Plus.StepArmNetwork
open Poly Peel Junction
open Few (SepX SepY SepZ Part Central)
namespace Arm05
set_option maxHeartbeats 2200000
variable {p q r : Box} {s w h : Int} {k : Nat}


open HalfNet
variable {ps : List Box} {n : Nat}

def Packed (s : Int) (k n : Nat) (p : Box) :=
  ∃ xs,Part s k p xs ∧ xs.length=n

theorem Packed.map {f : Box → Box} (a : Few.Action f) (g : Packed s k n p) :
    Packed s k n (f p) := by
  obtain ⟨xs,b,c⟩ := g
  exact ⟨_,moved a b,by simpa⟩

theorem packedIff (g : Cong p q) : Packed s k n p ↔ Packed s k n q := by
  induction g with
  | refl => rfl
  | trans _ _ u v => exact u.trans v
  | symm _ u => exact u.symm
  | move p x y =>
    refine ⟨Packed.map (Few.shift x y),fun g => ?_⟩
    have f := g.map (Few.shift (-x) (-y))
    rwa [show move (move p x y) (-x) (-y)=p by cases p;simp only [move,Box.mk.injEq];omega] at f
  | mirror p => exact ⟨Packed.map Few.reflect,Packed.map Few.reflect⟩
  | turn p =>
    refine ⟨Packed.map Few.rotate,fun g => ?_⟩
    have f := ((((g.map Few.rotate).map Few.rotate).map Few.rotate).map Few.rotate).map Few.rotate
    rwa [show turn (turn (turn (turn (turn (turn p)))))=p by cases p;simp [turn]] at f

abbrev Bar (s : Int) (k n : Nat) (w h : Int) := Packed s k n (tile w h 0)

theorem Packed.flip (g : Bar s k n w h) : Bar s k n h w := by
  have f := g.map Few.reflect
  rwa [show Poly.mirror (tile w h 0)=tile h w 0 by simp [Poly.mirror,tile,Int.add_comm]] at f

theorem Packed.data (g : Bar s k n w h) (z : 0<s) (l : 0<k) :
    0<w ∧ 0<h ∧ 0<n ∧ n≠2 ∧ (k:Int)*(w*h)=3*n*s^2 := by
  obtain ⟨ps,b,rfl⟩ := g
  have f := b.valid
  simp only [Box.ok,tile] at f
  have m := b.weightOf
  simp only [Junction.weight,Box.area,tile] at m
  have j := b.noTwo (by simp only [Central,tile];omega) z l
  have p := Int.mul_pos (show (0:Int)<k by omega) (Int.mul_pos f.1 f.2.1)
  have a : ps.length≠0 := by
    intro x;rw [x] at m;grind
  exact ⟨f.1,f.2.1,by omega,j,by grind⟩

def Cross (ps : List Box) (w : Int) :=
  ∃ d,0<d ∧ d<w ∧ ∀ p∈ps,p.b≤d ∨ d≤p.a

def Side (ps : List Box) (w h : Int) :=
  Cross ps w ∨ ∃ d,0<d ∧ d<h ∧ ∀ p∈ps,p.d≤d ∨ d≤p.c

def Separate (s : Int) (k n : Nat) (w h : Int) :=
  ∃ a b i j,a+b=w ∧ i+j=n ∧ Bar s k i a h ∧ Bar s k j b h

theorem splitLength {a b : Int} {i j : Nat} (z : 0<s) (l : 0<k)
    (g : Bar s k n w h) (t : a+b=w) (p : Bar s k i a h) (q : Bar s k j b h) : i+j=n := by
  have A := (p.data z l).2.2.2.2
  have B := (q.data z l).2.2.2.2
  have C := (g.data z l).2.2.2.2
  have P := Int.mul_pos z z
  subst w
  have E : (i:Int)+j=n := Int.eq_of_mul_eq_mul_left (show 3*s^2≠0 by grind) (by grind)
  omega

end Arm05
