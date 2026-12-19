import Plus.BorderRegions
open Poly Poly.Edge Rail20
open Cut20
namespace Border19
set_option maxHeartbeats 3300000
set_option linter.unusedSectionVars false
variable {p m : Nat} {s k t a b x y u v r z i j n w : Int} {ps ds : List Box} {q C D : Box} {c : Cell}
variable {up : Bool}


variable (H : Setup p m s k t ps)
include H

theorem restrict {B : Box} {f : Box → Bool}
    (i : ∀ c,B.has c → (hex s).has c ∧ ¬(cap s k t).has c)
    (j : ∀ q∈ps,∀ c,q.has c → (B.has c ↔ f q=true)) :
    Covers B (ps.filter f) := by
  intro c
  have w (L : List Box) (m : ∀ q∈L,q∈ps) :
      mass c (L.filter f)=if B.has c then mass c L else 0 := by
    induction L with
    | nil => simp [mass]
    | cons q L ih =>
      rw [List.forall_mem_cons] at m
      have v := j q m.1 c
      rw [List.filter_cons];split <;> simp only [mass,ih m.2,Box.ind] <;> grind
  rw [w ps (fun _ a => a)]
  split
  · next a =>
    have h := H.grid.cover c
    simp only [tiles,mass,Box.ind,if_neg (i c a).2,if_pos (i c a).1] at h
    rw [Box.ind,if_pos a];omega
  · next a => rw [Box.ind,if_neg a]

theorem upperCover : Covers (U s k) (team true ps) := by
  apply restrict H
  · have := short H;intro c h;simp only [U,Box.has,hex,cap] at h ⊢;omega
  intro q n c h;simp only [decide_eq_true_eq];exact onUpper H n h

theorem lowerCover : Covers (V s k) (team false ps) := by
  apply restrict H
  · have := short H;intro c h;simp only [V,Box.has,hex,cap] at h ⊢;omega
  intro q n c h;simp only [decide_eq_true_eq];exact onLower H n h

theorem restCover : Covers (E s k t) (rest ps) := by
  apply restrict H
  · have := short H;have := levels H;intro c h;simp only [E,Box.has,hex,cap] at h ⊢;omega
  intro q n c h;simp only [decide_eq_true_eq];exact onRest H n h

theorem large (n : q∈ps) (v : ¬moves q) : k<q.b-q.a ∧ k<q.f-q.e := by
  have b := restBounds H n v
  have a := ok H n;unfold Box.ok at a
  have i := short H;have j := levels H;have f := cheap H;have e := area H n
  have g := H.size
  have l : 2*k*(s+k)<q.area := by
    apply Int.lt_of_mul_lt_mul_left _ (show 0≤(p:Int) by omega);omega
  rw [clipArea] at l
  have h : 0≤bot q^2 ∧ 0≤tip q^2 := by
    unfold bot tip
    constructor <;> rw [show (2:Nat)=1+1 by rfl,Int.pow_succ,Int.pow_one] <;> apply Int.mul_nonneg <;> omega
  constructor
  · apply Classical.byContradiction
    intro u
    have := Int.mul_le_mul_of_nonneg_right (show 2*(q.b-q.a)≤2*k by omega) (show 0≤q.f-q.e by omega)
    have := Int.mul_le_mul_of_nonneg_left (show q.f-q.e≤s+k by omega) (show 0≤2*k by omega)
    omega
  apply Classical.byContradiction
  intro u
  have := Int.mul_le_mul_of_nonneg_right (show 2*(q.f-q.e)≤2*k by omega) (show 0≤q.b-q.a by omega)
  have := Int.mul_le_mul_of_nonneg_left (show q.b-q.a≤s+k by omega) (show 0≤2*k by omega)
  rw [show 2*(q.b-q.a)*(q.f-q.e)=2*(q.f-q.e)*(q.b-q.a) by grind] at l
  omega

end Border19
