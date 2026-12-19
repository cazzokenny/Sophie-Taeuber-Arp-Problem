import Plus.Step68Cuts
namespace Stair68
open Cut68
set_option maxHeartbeats 2000000
structure Box where
  l : Nat
  d : Nat
  r : Nat
  u : Nat
  deriving DecidableEq

def Box.ins (b : Box) (x y : Point) := x.inSeg b.l b.r ∧ y.inSeg b.d b.u
def Box.w (b : Box) := b.r-b.l
def Box.h (b : Box) := b.u-b.d
def apart (a b : Box) : Prop := a.r≤b.l ∨ b.r≤a.l ∨ a.u≤b.d ∨ b.u≤a.d
instance (a b : Box) : Decidable (apart a b) := by unfold apart;infer_instance
structure Grid where
  D : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  s : Nat
  t : Nat
  H : Nat
  K : Nat

namespace Grid
def boxes (g : Grid) : List Box :=
  [⟨0,0,g.b,g.s⟩,⟨0,g.s,g.a,g.H⟩,⟨g.a,g.s,g.b,g.D⟩,⟨g.a,g.D,g.c,g.H⟩,
   ⟨g.d,0,g.f,g.t⟩,⟨g.e,g.t,g.f,g.K⟩,⟨g.d,g.t,g.e,g.D⟩,⟨g.c,g.D,g.e,g.K⟩,
   ⟨g.b,0,g.d,g.D⟩]
def region (g : Grid) (x y : Point) :=
  (x.inSeg 0 g.c ∧ y.inSeg 0 g.H) ∨ (x.inSeg g.c g.f ∧ y.inSeg 0 g.K)
def ordered (g : Grid) :=
  0<g.a ∧ g.a<g.b ∧ g.b<g.c ∧ g.c<g.d ∧ g.d<g.e ∧ g.e<g.f ∧
  0<g.s ∧ g.s<g.D ∧ 0<g.t ∧ g.t<g.D ∧ g.D<g.H ∧ g.H<g.K
instance (g : Grid) : Decidable g.ordered := by unfold ordered;infer_instance

theorem splitSeg {x : Point} {a b : Rat} (c : Rat) (d : x.inSeg a b) :
    x.inSeg a c ∨ x.inSeg c b := by
  rcases x.total c with h|h
  · exact .inr ⟨h,d.2⟩
  exact .inl ⟨d.1,h⟩
theorem widen {x : Point} {a b c d : Nat} (h : x.inSeg a b) (i : c≤a) (j : b≤d) :
    x.inSeg c d :=
  ⟨x.down _ _ (Rat.natCast_le_natCast.mpr i) h.1,x.up _ _ (Rat.natCast_le_natCast.mpr j) h.2⟩

theorem cover {g : Grid} (p : g.ordered) (x y : Point) :
    g.region x y ↔ ∃ q∈g.boxes, q.ins x y := by
  unfold ordered at p
  simp only [region,boxes,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,
    exists_eq_left,Box.ins,show ((0:Nat):Rat)=0 by rfl]
  constructor
  · rintro (⟨h,k⟩|⟨h,k⟩)
    · rcases splitSeg g.D k with m|m
      · rcases splitSeg g.b h with u|u
        · rcases splitSeg g.s m with w|w
          · exact .inl ⟨u,w⟩
          rcases splitSeg g.a u with v|v
          · exact .inr (.inl ⟨v,widen (a:=g.s) (b:=g.D) w (by omega) (by omega)⟩)
          exact .inr (.inr (.inl ⟨v,w⟩))
        have z := widen (a:=g.b) (b:=g.c) (c:=g.b) (d:=g.d) u (by omega) (by omega)
        grind
      rcases splitSeg g.a h with u|u
      · have z := widen (a:=g.D) (b:=g.H) (c:=g.s) (d:=g.H) m (by omega) (by omega)
        grind
      grind
    rcases splitSeg g.D k with m|m
    · rcases splitSeg g.d h with u|u
      · have z := widen (a:=g.c) (b:=g.d) (c:=g.b) (d:=g.d) u (by omega) (by omega)
        grind
      rcases splitSeg g.t m with w|w
      · grind
      rcases splitSeg g.e u with v|v
      · grind
      have z := widen (a:=g.t) (b:=g.D) (c:=g.t) (d:=g.K) w (by omega) (by omega)
      grind
    rcases splitSeg g.e h with u|u
    · grind
    have z := widen (a:=g.D) (b:=g.K) (c:=g.t) (d:=g.K) m (by omega) (by omega)
    grind
  intro t
  have u : (0:Rat)≤g.a := Rat.natCast_nonneg
  have v : (g.a:Rat)≤g.c := Rat.natCast_le_natCast.mpr (by omega)
  have w : (g.b:Rat)≤g.c := Rat.natCast_le_natCast.mpr (by omega)
  have r : (g.c:Rat)≤g.d := Rat.natCast_le_natCast.mpr (by omega)
  have s : (g.c:Rat)≤g.e := Rat.natCast_le_natCast.mpr (by omega)
  have i : (g.e:Rat)≤g.f := Rat.natCast_le_natCast.mpr (by omega)
  have j : (g.d:Rat)≤g.f := Rat.natCast_le_natCast.mpr (by omega)
  have m : (0:Rat)≤g.b := Rat.natCast_nonneg
  have n : (0:Rat)≤g.s := Rat.natCast_nonneg
  have o : (0:Rat)≤g.t := Rat.natCast_nonneg
  have a : (0:Rat)≤g.D := Rat.natCast_nonneg
  have b : (g.s:Rat)≤g.H := Rat.natCast_le_natCast.mpr (by omega)
  have c : (g.t:Rat)≤g.K := Rat.natCast_le_natCast.mpr (by omega)
  have d : (g.D:Rat)≤g.H := Rat.natCast_le_natCast.mpr (by omega)
  have e : (g.D:Rat)≤g.K := Rat.natCast_le_natCast.mpr (by omega)
  have f := x.total g.c
  unfold Point.inSeg at *
  grind [Point.down,Point.up]
end Grid
end Stair68
