import Poly
import Poly.Widths
namespace Poly
def widths3 (p : Box) := [X p,Y p,Z p]
theorem Cong.perm {p q} (h : Cong p q) :
    (widths3 p).Perm (widths3 q) := by
  induction h with
  | refl => exact .refl _
  | move p x y =>
    have h : widths3 (Poly.move p x y) = widths3 p := by
      simp [widths3,X,Y,Z,Poly.move]; omega
    rw [h]
  | turn p =>
    have h : widths3 (Poly.turn p) = [Y p,Z p,X p] := by
      simp [widths3,X,Y,Z,Poly.turn]; omega
    rw [h]
    exact List.perm_append_comm (l₁:=[X p]) (l₂:=[Y p,Z p])
  | mirror p =>
    have h : widths3 (Poly.mirror p) = [Y p,X p,Z p] := by
      simp [widths3,X,Y,Z,Poly.mirror]
    rw [h]
    exact .swap _ _ _
  | trans _ _ hp hq => exact hp.trans hq
  | symm _ hp => exact hp.symm

theorem Cong.sameArea {p q} (h : Cong p q) : p.area = q.area := by
  induction h with
  | refl => rfl
  | move => simp only [Box.area,Poly.move]; grind
  | turn => exact (areaTurn _).symm
  | mirror => exact (areaMirror _).symm
  | trans _ _ hp hq => exact hp.trans hq
  | symm _ hp => exact hp.symm

theorem perm2 {a b u v : Int} (h : [a,b].Perm [u,v]) :
    a = u ∧ b = v ∨ a = v ∧ b = u := by
  have hh := h.mem_iff.mpr (List.mem_cons_self (a:=u) (l:=[v]))
  simp at hh
  rcases hh with rfl|rfl
  · have := (List.perm_cons _).mp h; simp_all
  · have := (List.perm_cons _).mp ((List.Perm.swap _ _ _).trans h); simp_all

theorem perm3 {a b c u v w : Int} (h : [a,b,c].Perm [u,v,w]) :
    a=u ∧ b=v ∧ c=w ∨ a=u ∧ c=v ∧ b=w ∨
    b=u ∧ a=v ∧ c=w ∨ b=u ∧ c=v ∧ a=w ∨
    c=u ∧ a=v ∧ b=w ∨ c=u ∧ b=v ∧ a=w := by
  have hh : u ∈ [a,b,c] := h.mem_iff.mpr (by simp)
  simp at hh
  rcases hh with rfl|rfl|rfl
  · have := perm2 ((List.perm_cons _).mp h); grind
  · have := perm2 ((List.perm_cons _).mp ((List.Perm.swap _ _ _).trans h)); grind
  · have w1 : [u,a,b].Perm [a,b,u] := List.perm_append_comm (l₁:=[u]) (l₂:=[a,b])
    have := perm2 ((List.perm_cons _).mp (w1.trans h)); grind

theorem permCong {p q : Box} (ha : p.area = q.area) (e : (widths3 p).Perm (widths3 q)) :
    Cong p q := by
  apply widthsComplete _ _ ha
  have z := perm3 e
  simp only [anyOrder, sameDims, X,Y,Z, turn,mirror] at *
  grind

theorem equalAreaShape {p q : Box} (ha : p.area = q.area) :
    Cong p q ↔ (widths3 p).Perm (widths3 q) := ⟨Cong.perm, permCong ha⟩

def stretch (k : Int) (p : Box) : Box :=
  ⟨p.a*k,p.b*k,p.c*k,p.d*k,p.e*k,p.f*k⟩

theorem scaleOK {k : Int} (hk : 0 < k) {p} (h : Box.ok p) : (stretch k p).ok := by
  simp only [stretch,Box.ok,←Int.add_mul, Int.mul_lt_mul_right hk,Int.mul_le_mul_right hk]
  exact h

theorem scaleArea (k : Int) (p : Box) : (stretch k p).area = k^2*p.area := by
  simp only [stretch, Box.area]; grind

def down (k : Int) (hk : 0 < k) (t : Cell) : Cell where
  x := t.x / k
  y := t.y / k
  z := t.z / k
  low := by
    apply (Int.le_ediv_iff_mul_le hk).mpr
    have := t.low
    have a := (Int.le_ediv_iff_mul_le hk).mp (Int.le_refl (t.x/k))
    have b := (Int.le_ediv_iff_mul_le hk).mp (Int.le_refl (t.y/k))
    rw [Int.add_mul];omega
  high := by
    have a := (Int.ediv_lt_iff_lt_mul hk).mp (show t.x/k < t.x/k+1 by omega)
    have b := (Int.ediv_lt_iff_lt_mul hk).mp (show t.y/k < t.y/k+1 by omega)
    have h := t.high
    suffices t.z/k < t.x/k + t.y/k + 1 + 1 by omega
    rw [Int.ediv_lt_iff_lt_mul hk]
    simp only [Int.add_mul,Int.one_mul] at *
    omega

theorem down_ind (k : Int) (hk : 0 < k) (p : Box) (t : Cell) :
    (stretch k p).ind t = p.ind (down k hk t) := by
  simp only [Box.ind,Box.has,down,stretch,Int.le_ediv_iff_mul_le hk,Int.ediv_lt_iff_lt_mul hk]

theorem down_mass (k : Int) (hk : 0 < k) (ps : List Box) (t : Cell) :
    mass t (ps.map (stretch k)) = mass (down k hk t) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, mass, down_ind k hk, ih]

theorem coversScale {p ps} (h : Covers p ps) (k : Int) (hk : 0 < k) :
    Covers (stretch k p) (ps.map (stretch k)) := by
  intro t
  rw [down_mass k hk,down_ind k hk,h]

theorem Perfect.scale {s n ps} (h : Perfect s n ps) (k : Int) (hk : 0 < k) :
    Perfect (s*k) n (ps.map (stretch k)) := by
  refine ⟨Int.mul_pos h.side hk,h.nontrivial,by simp [h.count],?_,?_,?_,?_⟩
  · intro p hp; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
    exact scaleOK hk (h.valid _ hu)
  · intro p hp; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
    have he := h.area _ hu
    rw [scaleArea,Int.mul_assoc,he]; grind
  · have z := h.unique
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map] at z
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map,List.pairwise_map]
    refine z.imp ?_
    intro p q hpq eq
    have a (w : Box) : (stretch k w).spectrum = k^2*w.spectrum := by
      simp only [Box.spectrum, stretch];grind
    rw [a,a] at eq
    exact hpq (Int.eq_of_mul_eq_mul_left (by rw [Int.pow_succ,Int.pow_one]; exact Int.ne_of_gt (Int.mul_pos hk hk)) eq)
  · have v : stretch k (hex s) = hex (s*k) := by simp [hex,stretch,Int.neg_mul]
    rw [← v]; exact coversScale h.covers k hk
#print axioms equalAreaShape
#print axioms Perfect.scale
end Poly
