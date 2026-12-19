import Plus.StableRounds
open Std Lean.Grind LinearProof Frames39 Frames39.Grouping
open Poly.Spectrum (Triple tadd normD dotD MatrixData posD csD)
namespace Stable25
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {I K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

structure Entry (I K : Type) where
  i : I
  j : I
  g : Turn K
  w : K

variable {M : MatrixData I K} {G : Moves K} {L : List (Entry I K)}
    {x y c : I → K} {R : Rel I} {i j : I}

def positive (M : MatrixData I K) (x : I → K) :=
  (∀ i,0<x i) ∧ (∀ i,0<M.area x i) ∧ ∀ i j,M.area x i=M.area x j

def value (M : MatrixData I K) (x : I → K) (e : Entry I K) :=
  e.w * delta (x e.i) (x e.j) (M.A x e.i) (e.g (M.A x e.j))
def edges (M : MatrixData I K) (L : List (Entry I K)) (x : I → K) := total L (value M x)
def correction (M : MatrixData I K) (c x : I → K) :=
  total M.ids (fun i => c i*M.area x i)
def occurs (L : List (Entry I K)) (i j : I) :=
  ∃ e∈L,0<e.w ∧ e.i=i ∧ e.j=j

structure Form (M : MatrixData I K) (G : Moves K) (L : List (Entry I K)) (c : I → K) : Prop where
  legal : ∀ e∈L, G.ok e.g ∧ 0≤e.w
  balance : total M.ids c=0
  global : ∀ y,0≤edges M L y+correction M c y

theorem zeroSum {J : Type} (T : List J) (f : J → K) (h : ∀ i∈T,f i=0) :
    total T f=0 := by
  induction T with
  | nil => simp [total]
  | cons i l ih =>
    rw [List.forall_mem_cons] at h
    have := ih h.2
    simp only [total,List.map_cons,List.sum_cons,h.1] at *;grind

theorem sumEq {J : Type} (T : List J) {f g : J → K} (h : ∀ i∈T,f i=g i) :
    total T f=total T g := by unfold total;rw [List.map_congr_left h]

theorem balanceRoot (h : positive M x) (b : total M.ids c=0) : correction M c x=0 := by
  unfold correction
  cases e : M.ids with
  | nil => simp [total]
  | cons i l =>
    rw [e] at b
    rw [sumEq (i::l) (g:=fun j => M.area x i*c j)
      (by intro j _;have := h.2.2 i j;grind),sumScale,b];grind

theorem signed (p : positive M x) (a : Form M G L c) {e : Entry I K} (m : e∈L) :
    value M x e≤0 ∧ (value M x e=0 → 0<e.w → x e.i=x e.j ∧ M.A x e.i=e.g (M.A x e.j)) := by
  obtain ⟨k,w⟩ := a.legal e m
  obtain ⟨v,z⟩ := equalSign (u:=M.A x e.i) (v:=e.g (M.A x e.j))
    (p.1 e.i) (p.1 e.j) (p.2.1 e.i) (by rw [G.iso k];exact p.2.2 _ _)
  unfold value
  have hn := OrderedRing.mul_le_mul_of_nonneg_left v w
  refine ⟨by grind,fun y q => z ?_⟩
  by_cases d : delta (x e.i) (x e.j) (M.A x e.i) (e.g (M.A x e.j))<0
  · have := OrderedRing.mul_lt_mul_of_pos_left d q;grind
  grind

theorem alignedRoot (p : positive M x) (a : Form M G L c) {e : Entry I K} (m : e∈L) (q : 0<e.w) :
    x e.i=x e.j ∧ M.A x e.i=e.g (M.A x e.j) := by
  obtain ⟨z,r⟩ := equality L (value M x) (fun _ v => (signed p a v).1)
  have t := a.global x
  rw [balanceRoot p a.balance,edges] at t
  exact (signed p a m).2 (r (by grind) e m) q

theorem edgeExpansion (p : positive M x) (a : Form M G L c) (y : I → K) (t : K) :
    edges M L (plus x t y)=t^2*edges M L y := by
  unfold edges;rw [←sumScale]
  apply sumEq
  intro e m
  obtain ⟨k,w⟩ := a.legal e m
  unfold value
  by_cases b : e.w=0
  · rw [b];grind
  obtain ⟨h,g⟩ := alignedRoot p a m (by grind)
  rw [M.linear,M.linear,G.linear k]
  change e.w * delta (x e.i+t*y e.i) (x e.j+t*y e.j) _ _=_
  rw [deltaMove h g];grind

theorem linearPart (p : positive M x) (a : Form M G L c) (y : I → K) :
    total M.ids (fun i => c i*M.J x y i)=0 := by
  apply zeroSlope (a.global y)
  intro t
  have e : correction M c (plus x t y)=correction M c x +
      t*total M.ids (fun i => c i*M.J x y i)+t^2*correction M c y := by
    unfold correction
    rw [←sumScale,←sumScale,←Slice.totalPlus,←Slice.totalPlus]
    apply sumEq;intro i _;rw [M.expansion];grind
  have h := a.global (plus x t y)
  rw [edgeExpansion p a,e,balanceRoot p a.balance] at h
  grind

/-- All area multipliers vanish. We test the differential in the
unique direction whose area load is the vector of multipliers itself. -/
theorem vanish (p : positive M x) (a : Form M G L c) : ∀ i,c i=0 := by
  obtain ⟨y,e,_⟩ := M.invertible x p.2.1 c
  have z := linearPart p a y;rw [e] at z
  have h := equality M.ids (fun i => (-1:K)*(c i*c i)) (by
    intro i _;have := OrderedRing.sq_nonneg (a:=c i);grind)
  have b := h.2 (by rw [sumScale,z];grind)
  intro i
  have k := b i (M.full i)
  by_cases l : c i=0
  · exact l
  have := OrderedRing.sq_pos l;grind

theorem edgePositive (p : positive M x) (a : Form M G L c) (y : I → K) : 0≤edges M L y := by
  have w : correction M c y=0 := zeroSum _ _ (fun i _ => by rw [vanish p a i];grind)
  have := a.global y;rw [w] at this;grind
end Stable25
