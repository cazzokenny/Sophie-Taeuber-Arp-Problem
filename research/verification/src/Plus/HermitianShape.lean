import Plus.HermitianLines
open Std Lean.Grind
namespace Shape24
set_option maxHeartbeats 2500000
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
attribute [local instance] Semiring.natCast Ring.intCast
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false

variable {h k l : H K}
def H.swap (h : H K) : H K := ⟨h.t,h.s,h.u,h.v⟩
def H.third (h : H K) : H K := ⟨h.s,h.r,h.s-h.u,h.v⟩

/-- Normalized support action. Translations have already been divided out.
The generators interchange the first two widths, interchange the last two
widths, and exchange the two cuts respectively. -/
inductive Cong : H K → H K → Prop where
| refl (h : H K) : Cong h h
| st (h : H K) : Cong h h.swap
| tr (h : H K) : Cong h h.third
| half (h : H K) : Cong h h.conj
| symm {h k} : Cong h k → Cong k h
| trans {h k l} : Cong h k → Cong k l → Cong h l

theorem Cong.rel (a : Cong h k) : Rel h k := by
  induction a with
  | refl => exact Rel.refl _
  | half => exact Rel.bar _
  | st =>
    right;refine ⟨F,E,lF,lE,by simp only [F,E,D,N];grind,?_⟩
    intro z;simp only [H.swap,H.conj,H.Q,N,mix,E,F];grind
  | tr =>
    right
    refine ⟨E,⟨1,0,-1,0⟩,lE,⟨z1,z0,z1.neg,z0⟩,by simp only [E,D,N];grind,?_⟩
    intro z;simp only [H.third,H.r,H.conj,H.Q,N,mix,E];grind
  | symm _ a => exact a.symm
  | trans _ _ a b => exact a.trans b

theorem H.Reduced.tile (g : h.Reduced) : h.Tile := by
  have := g.sizes
  unfold H.Reduced at g
  unfold H.Tile H.Pos;grind

theorem turnOrder (g : h.Tile) : ∃ k, Cong h k ∧ k.Reduced := by
  have u : 0<h.r := by
    have y := g.1.2
    have n := OrderedRing.sq_nonneg (a:=h.s-h.t)
    have m := OrderedRing.sq_nonneg (a:=h.v)
    by_cases p : 0<h.r
    · exact p
    have s := g.1.1;have t := g.2.1
    unfold H.r at p
    have w := OrderedRing.mul_le_mul_of_nonneg_right (show h.s+h.t≤2*h.u by grind) (show 0≤h.s+h.t by grind)
    have z := OrderedRing.mul_le_mul_of_nonneg_left (show h.s+h.t≤2*h.u by grind) (show 0≤2*h.u by grind)
    unfold H.det at y;grind
  have p : ∃ k, Cong h k ∧ 0<k.s ∧ k.s≤k.t ∧ 2*k.u≤k.s ∧ -k.u≤k.v ∧ k.v≤k.u := by
    have s := g.1.1
    unfold H.Tile at g
    by_cases b : h.s≤h.t
    · by_cases d : h.t≤h.r
      · exact ⟨h,.refl _,by unfold H.r at *;grind⟩
      by_cases e : h.s≤h.r
      · exact ⟨h.third,.tr _,by simp only [H.third,H.r] at *;grind⟩
      exact ⟨h.third.swap,(Cong.tr _).trans (.st _),by simp only [H.third,H.swap,H.r] at *;grind⟩
    by_cases d : h.s≤h.r
    · exact ⟨h.swap,.st _,by simp only [H.swap,H.r] at *;grind⟩
    by_cases e : h.t≤h.r
    · exact ⟨h.swap.third,(Cong.st _).trans (.tr _),by simp only [H.third,H.swap,H.r] at *;grind⟩
    exact ⟨h.swap.third.swap,((Cong.st _).trans (.tr _)).trans (.st _),
      by simp only [H.third,H.swap,H.r] at *;grind⟩
  obtain ⟨k,x,y⟩ := p
  by_cases f : 0≤k.v
  · exact ⟨k,x,by unfold H.Reduced;grind⟩
  exact ⟨k.conj,x.trans (.half _),by simp only [H.Reduced,H.conj];grind⟩

theorem classification (a : h.Tile) (b : k.Tile) : Cong h k ↔ Rel h k := by
  refine ⟨Cong.rel,?_⟩
  intro e
  obtain ⟨p,f,g⟩ := turnOrder a
  obtain ⟨q,u,v⟩ := turnOrder b
  have d := unique g v ((f.rel.symm.trans e).trans u.rel)
  subst q;exact f.trans u.symm

def region (h : H K) (x y : K) :=
  0≤x ∧ x≤h.s ∧ 0≤y ∧ y≤h.t ∧ h.u+h.v≤x+y ∧ x+y≤h.s+h.t-h.u+h.v
theorem generators (h : H K) (x y : K) :
    (region h x y ↔ region h.swap y x) ∧
    (region h x y ↔ region h.conj (h.s-x) (h.t-y)) ∧
    (region h x y ↔ region h.third x (h.s+h.t-h.u+h.v-x-y)) := by
  simp only [region,H.swap,H.conj,H.third,H.r];grind
end Shape24
