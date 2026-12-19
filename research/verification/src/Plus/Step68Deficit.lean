import Plus.Step68Tiling
import Plus.Step68Distinct
namespace Grid68
open Mondrian Count68
set_option maxHeartbeats 1200000
def width (a : Rect) := a.u-a.x
def height (a : Rect) := a.v-a.y
def hor (a : Rect) := (a.x,a.u)
def vert (a : Rect) := (a.y,a.v)
def deficit (l : List Rect) := l.length-widths l
variable {l k : List Rect} {D n : Nat}
theorem nwidths (l : List Rect) : widths l = card (l.map width) := rfl
theorem nloss (l : List Rect) : deficit l = loss (l.map width) := by
  unfold deficit loss;rw [List.length_map,nwidths]

theorem locations (l : List Rect) :
    unaligned l=true ↔ (l.map hor).Nodup ∧ (l.map vert).Nodup := by
  change (card (l.map hor)==l.length && card (l.map vert)==l.length)=true ↔ _
  rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq,←iffLen,←iffLen,List.length_map,List.length_map]

theorem deleteLoss (k₁ : k.Sublist l) : deficit k≤deficit l := by
  rw [nloss,nloss];exact shrink (k₁.map width)
theorem deleteAligned (k₁ : k.Sublist l) (h : unaligned l=true) : unaligned k=true := by
  rw [locations] at h ⊢
  exact ⟨h.1.sublist (k₁.map hor),h.2.sublist (k₁.map vert)⟩

theorem heights (t : Tiling D n l) (a b : Rect) (m : a∈l) (p : b∈l) :
    width a=width b ↔ height a=height b := by
  obtain ⟨i,_,j,_,u⟩ := t.pieces a m
  obtain ⟨r,_,s,_,v⟩ := t.pieces b p
  have e : 0<n := by
    have := t.positive;have := Nat.mul_pos this this
    by_cases q : n=0
    · rw [q,Nat.zero_mul,Nat.zero_mul] at u;omega
    omega
  rw [Nat.mul_assoc] at u v
  have h := Nat.eq_of_mul_eq_mul_left e (u.trans v.symm)
  unfold width height
  constructor
  · intro k;rw [←k] at h;exact Nat.eq_of_mul_eq_mul_left (by omega) h
  intro k;rw [←k] at h;exact Nat.eq_of_mul_eq_mul_right (by omega) h

theorem equalCounts (t : Tiling D n l) : widths l=card (l.map height) := by
  rw [nwidths];exact invariant fun a m b p => heights t a b m p

-- Affine changes in the two projections need only preserve equality
-- and inequality of lengths or interval labels, separately in each axis.
theorem transport {J U : Type} [BEq J] [LawfulBEq J] [BEq U] [LawfulBEq U]
    {T : Type} {f : T → J} {g : T → U} {s : List T}
    (eq : ∀ a∈s, ∀ b∈s, f a=f b ↔ g a=g b) :
    loss (s.map f)=loss (s.map g) ∧ ((s.map f).Nodup ↔ (s.map g).Nodup) := by
  unfold loss
  rw [←iffLen,←iffLen,invariant eq,List.length_map,List.length_map]
  exact ⟨rfl,Iff.rfl⟩

theorem collapse {a b c : Rat} (k : c≠0) : a*c=b*c ↔ a=b := by
  constructor
  · intro h
    have z := Rat.mul_inv_cancel _ k
    calc
      _ = a*c*c⁻¹ := by rw [Rat.mul_assoc,z];grind
      _ = _ := by rw [h,Rat.mul_assoc,z];grind
  intro h;rw [h]

theorem rescale (x y z t a b : Rat) (v : a≠0) :
    ((a*x+b,a*y+b)=(a*z+b,a*t+b) ↔ (x,y)=(z,t)) ∧
    ((a*y+b)-(a*x+b)=(a*t+b)-(a*z+b) ↔ y-x=t-z) := by
  have i := collapse (a:=x) (b:=z) v
  have j := collapse (a:=y) (b:=t) v
  have k := collapse (a:=y-x) (b:=t-z) v
  simp only [Prod.mk.injEq]
  constructor
  · rw [←i,←j];grind
  rw [←k];grind

def freeBound (n : Nat) := if n≤21 then 10 else 4
def Accept (l : List Rect) :=
  1≤deficit l ∧ (unaligned l=true → 20≤l.length ∧ freeBound l.length≤deficit l)

-- This is precisely the reduction still needed to use the finite table
-- for a universal upper bound. No generator completeness is presumed.
def Reduces (L : List Record) (l : List Rect) :=
  deficit l=0 ∨ unaligned l=true →
  ∃ r∈L, r.n≤l.length ∧ deficit (data r)≤deficit l ∧ (unaligned l=true → unaligned (data r)=true)

theorem tableBound {L : List Record} {k : Nat} {s : List (Nat × Nat)}
    (audit : Audit L k s) {r : Record} (m : r∈L) : Accept (data r) := by
  obtain ⟨a,_,_,h,w⟩ := verified audit r m
  unfold Accept deficit freeBound;rw [a.size]
  refine ⟨by omega,?_⟩
  intro t;have := w t;split <;> omega

theorem reduceBound {L : List Record} {k : Nat} {s : List (Nat × Nat)}
    (audit : Audit L k s) (h : Reduces L l) : Accept l := by
  constructor
  · by_cases z : deficit l=0
    · obtain ⟨r,m,_,p,_⟩ := h (.inl z)
      exact Nat.le_trans (tableBound audit m).1 p
    omega
  intro u
  obtain ⟨r,m,a,p,q⟩ := h (.inr u)
  obtain ⟨e,f⟩ := (tableBound audit m).2 (q u)
  have b := (verified audit r m).1.size
  unfold freeBound at *
  split <;> split at f <;> omega

theorem noUnion {L : List Record} {q : Nat} {s : List (Nat × Nat)}
    (audit : Audit L q s) (sub : k.Sublist l) (d : widths l=l.length) (v : Reduces L k) :
    False := by
  have z := deleteLoss sub;have := (reduceBound audit v).1
  unfold deficit at *;omega
end Grid68
