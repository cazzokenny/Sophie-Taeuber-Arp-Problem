import Plus.Lengths73
open Poly Poly.Lengths Peel
namespace Exact.Data
set_option maxHeartbeats 1400000
variable {N m r : Nat} (d : Data N m r)
def arms (i : Nat) (x : Rat) := x=d.u i ∨ x=d.v i

theorem headOrder {i j : Nat} (a : i+1=j) (b : j=m) (p : 2≤i) {x y}
    (hx : d.arms i x) (hy : d.arms j y) : x<y := by
  have l := d.uLaw.product i (by omega) (by omega)
  have z := d.uStart
  rw [a,b,z] at l
  have e := congrArg (fun t : Nat => (t:Rat)) (a.trans b)
  dsimp only at e;rw [cast1] at e
  have f := congrArg (fun t : Rat => t*d.D) e;dsimp only at f
  have t := d.mD
  have q : d.A<d.D := by
    have y := Rat.mul_lt_mul_of_pos_right d.ws d.M
    rw [d.WD] at y;grind
  have w := d.unitGap
  have v := d.vu (j:=i) (by omega) (by omega)
  have v' := d.vu (j:=j) (by omega) (by omega)
  have r : d.v j=d.W := by rw [b];unfold Data.v;rw [z];grind
  unfold arms at *;grind

theorem vertical (odd : N%2=1) {i j : Nat} (a : 2≤i) (b : j≤d.ell)
    (ij : i<j) {x y} (hx : d.atWeight i x) (hy : d.atWeight j y)
    (xi : d.arms i x → i≤m) (yj : d.arms j y → j≤m) : x≠y := by
  by_cases e : i%2=j%2
  · have := d.ordered odd a (d.cap b) ij e hx hy;grind
  have z (l : Nat) (p : 2≤l) (q : l≤m) (v : Rat) (u : d.arms l v) :
      side l ((m-l)/2) v := by
    have g := d.indexParity odd (j:=l) (by omega) q
    rcases u with rfl|rfl
    · exact g.1
    · exact g.2
  by_cases h : d.arms i x
  · have k := z i a (xi h) x h
    by_cases w : d.arms j y
    · have l := z j (by omega) (yj w) y w
      have := xi h;have := yj w
      by_cases t : i+2≤m
      · exact conflict k l e (by omega)
      have := d.headOrder (by omega) (by omega) a h w
      grind
    have v : y=d.g j := by unfold atWeight arms at *;grind
    rw [v];exact conflict k (d.gParity odd (by omega) b) e (by omega)
  have r : x=d.g i := by unfold atWeight arms at *;grind
  rw [r]
  have k := d.gParity odd (j:=i) (by omega) (by omega)
  by_cases w : d.arms j y
  · exact conflict k (z j (by omega) (yj w) y w) e (by omega)
  have v : y=d.g j := by unfold atWeight arms at *;grind
  rw [v];exact conflict k (d.gParity odd (by omega) b) e (by omega)

def track (b : Option Bool) (j : Nat) := match b with
  | none => d.g j
  | some t => d.X t j
def height (b : Option Bool) := match b with
  | none => d.ell
  | some _ => m
theorem ellbounds : m≤d.ell ∧ d.ell≤m+1 := by
  unfold ell;have := d.rem;omega
theorem heightLe (b : Option Bool) : d.height b≤d.ell := by
  cases b with
  | none => exact Nat.le_refl _
  | some => exact d.ellbounds.1

theorem unique (odd : N%2=1) {i j : Nat} {f g : Option Bool}
    (a : 2≤i) (b : i≤d.height f) (u : 2≤j) (v : j≤d.height g)
    (h : d.track f i=d.track g j) : i=j ∧ f=g := by
  have lemma1 (t : Option Bool) (k : Nat) (l : 2≤k) (r : k≤d.height t) :
      d.atWeight k (d.track t k) ∧ (d.arms k (d.track t k) → k≤m) := by
    cases t with
    | some w => exact ⟨d.slot w,fun _ => r⟩
    | none =>
      have z := (d.midrange odd l r).2.2
      exact ⟨.inr (.inr ⟨r,rfl⟩),by
        intro q;change d.arms k (d.g k) at q;unfold arms at q
        have := d.vu (j:=k) (by omega) (d.cap r);grind⟩
  have x := lemma1 f i a b;have y := lemma1 g j u v
  have lb := Nat.le_trans b (d.heightLe f)
  have rb := Nat.le_trans v (d.heightLe g)
  have eq : i=j := by
    by_cases t : i<j
    · exact False.elim (d.vertical odd a rb t x.1 y.1 x.2 y.2 h)
    by_cases s : j<i
    · exact False.elim (d.vertical odd u lb s y.1 x.1 y.2 x.2 h.symm)
    omega
  subst j
  have w := d.vu (j:=i) (by omega) (d.cap lb)
  have s := (d.midrange odd a lb).2.2
  refine ⟨rfl,?_⟩
  cases f <;> cases g <;> simp only [track,X] at h <;> grind

theorem lemma73 (odd : N%2=1) :
    (∀ b i, 2≤i → i≤d.height b → 0<d.track b i ∧ d.A<(d.track b i)^2) ∧
    (∀ f g i j, 2≤i → i≤d.height f → 2≤j → j≤d.height g →
      d.track f i=d.track g j → i=j ∧ f=g) ∧
    (∃ us u v, Names (gold N m r) us ∧ u<d.S ∧ v<d.S ∧
      Plan d.A d.B d.S d.c ((us.map (bar d.A))++[shape u v d.c])) := by
  refine ⟨?_,fun _ _ _ _ a b c e => d.unique odd a b c e,d.centre⟩
  intro t i a b
  apply d.long odd a (d.cap (Nat.le_trans b (d.heightLe t)))
  cases t with
  | none => exact .inr (.inr ⟨b,rfl⟩)
  | some w => exact d.slot w
#print axioms lemma73
end Exact.Data
