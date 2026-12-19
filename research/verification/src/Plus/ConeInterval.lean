import Plus.Paths
/-! The order-topology part of Study 13. Completeness is the least
upper bound property of the scalar field, with no path assumption. -/
open Std Lean.Grind
namespace Orientation.Four
set_option maxHeartbeats 600000
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
def completeOrder (K : Type) [LE K] :=
  ∀ P : K → Prop, (∃ x, P x) → (∃ b, ∀ x, P x → x ≤ b) →
    ∃ s, (∀ x, P x → x ≤ s) ∧ ∀ b, (∀ x, P x → x ≤ b) → s ≤ b
def around (P : K → Prop) (x : K) :=
  ∃ a b, a < x ∧ x < b ∧ ∀ y, a < y → y < b → P y

theorem between {a b : K} (h : a < b) : ∃ t, a<t ∧ t<b := by
  have := Field.mul_inv_cancel (show (2:K)≠0 by grind)
  refine ⟨(a+b)*2⁻¹,?_⟩
  have e : 2*((a+b)*2⁻¹)=a+b := by grind
  grind

theorem interAround {P Q : K → Prop} {x : K} (p : around P x) (q : around Q x) :
    around (fun y => P y ∧ Q y) x := by
  classical
  obtain ⟨a,b,ha,hb,f⟩ := p
  obtain ⟨c,d,hc,hd,g⟩ := q
  refine ⟨if a<c then c else a, if b<d then b else d,by grind,by grind,?_⟩
  intro y hy hz
  exact ⟨f _ (by grind) (by grind),g _ (by grind) (by grind)⟩

theorem linearAround {m k t : K} (h : 0<m*t+k) :
    around (fun s => 0<m*s+k) t := by
  by_cases z : m=0
  · refine ⟨t-1,t+1,by grind,by grind,?_⟩;intro s _ _;subst m; grind
  let u := -(k*m⁻¹)
  have e : m*u+k=0 := by
    have := Field.mul_inv_cancel z
    unfold u;grind
  by_cases p : 0<m
  · have w : ∀ x, 0<m*x+k ↔ u<x := by
      intro x
      constructor
      · intro g
        by_cases l : u<x
        · exact l
        have := OrderedRing.mul_le_mul_of_nonneg_left (show x≤u by grind) (show 0≤m by grind)
        grind
      · intro g
        have := OrderedRing.mul_lt_mul_of_pos_left g p;grind
    exact ⟨u,t+1,(w _).mp h,by grind,fun s fs _ => (w _).mpr fs⟩
  · have w : ∀ x, 0<m*x+k ↔ x<u := by
      intro x
      constructor
      · intro g
        by_cases l : x<u
        · exact l
        have := OrderedRing.mul_le_mul_of_nonneg_left (show u≤x by grind) (show 0≤ -m by grind)
        grind
      · intro g
        have := OrderedRing.mul_lt_mul_of_pos_left g (show 0< -m by grind);grind
    exact ⟨t-1,u,by grind,(w _).mp h,fun s _ fs => (w _).mpr fs⟩

theorem unitConnected (hK : completeOrder K) (P Q : K → Prop)
    (first : P 0) (last : Q 1)
    (op : ∀ t, P t → around P t) (oq : ∀ t, Q t → around Q t)
    (part : ∀ t, 0≤t → t≤1 → (P t ↔ ¬ Q t)) : False := by
  classical
  let R := fun x => 0≤x ∧ x≤1 ∧ P x
  have a : R 0 := ⟨by grind,by grind,first⟩
  obtain ⟨s,up,lo⟩ := hK R ⟨0,a⟩ ⟨1,fun _ h => h.2.1⟩
  have le := lo 1 (fun _ h => h.2.1)
  have ge := up _ a
  by_cases h : P s
  · have lt : s<1 := by
      have := part 1 (by grind) (by grind);grind
    obtain ⟨i,j,hi,hj,f⟩ := op s h
    obtain ⟨t,ht,gt⟩ := between (show s < if j<1 then j else 1 by grind)
    have := up t ⟨by grind,by grind,f _ (by grind) (by grind)⟩
    grind
  · have q : Q s := by have := part s ge le;grind
    obtain ⟨i,j,hi,hj,g⟩ := oq s q
    have w : ∀ x, R x → x ≤ i := by
      intro x hx
      have l := up x hx
      have u := (part _ hx.1 hx.2.1).mp hx.2.2
      by_cases z : i<x
      · exact False.elim (u (g _ z (by grind)))
      · grind
    have := lo _ w;grind

#print axioms unitConnected
end Orientation.Four
