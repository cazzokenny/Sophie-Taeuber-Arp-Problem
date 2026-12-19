import Plus.GroupGaps
namespace Frames39.Spread
set_option maxHeartbeats 1400000
variable {I : Type}
structure Level (I : Type) where
  gap : Gap
  above : I → Bool
  dual : I → Bool
def total (B : List I) (w : I → Nat) := (B.map w).sum
def hit (J : I → Bool) (i : I) : Nat := if J i then 1 else 0
def score (Z : List (Level I)) (mid : I → Nat) (i : I) :=
  mid i+(Z.map (fun c => c.gap.width*(hit c.above i+hit c.dual i))).sum
def extremal (Z : List (Level I)) (P Q : List I) :=
  ∀ c∈Z, total P (hit c.above)=total Q (hit c.above)+c.gap.high ∧
    total P (hit c.dual)=total Q (hit c.dual)+c.gap.low

theorem step (B : List I) (Z : List (Level I)) (mid : I → Nat) (c : Level I) :
    total B (score (c::Z) mid)=total B (score Z mid)+
      c.gap.width*(total B (hit c.above)+total B (hit c.dual)) := by
  induction B with
  | nil => simp [total]
  | cons i B ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    simp only [score,List.map_cons,List.sum_cons];grind

theorem layerCake {Z : List (Level I)} {mid : I → Nat} {P Q : List I}
    (e : extremal Z P Q) :
    total P (score Z mid)+total Q mid=
    total Q (score Z mid)+total P mid+cost (Z.map Level.gap) := by
  induction Z with
  | nil =>
    have s : score ([] : List (Level I)) mid=mid := by funext i;simp [score]
    rw [s];simp [cost];omega
  | cons c Z ih =>
    obtain ⟨f,g⟩ := e c (by simp)
    have := ih (fun x m => e x (by simp [m]))
    rw [step,step,f,g]
    simp only [List.map_cons,cost,List.sum_cons] at this ⊢
    grind

/-- Inputs are the two extremal bases, the common valuation after column
    scaling, and the pre-scaling minor budget. The central gap is kept
    separate since the theorem only charges the two outer sequences. -/
structure Certificate (Z : List (Level I)) (p t : Nat) where
  top : List I
  bottom : List I
  mid : I → Nat
  ext : extremal Z top bottom
  crosses : total bottom mid≤total top mid
  u : Nat
  v : Nat
  normalized : u+total bottom (score Z mid)=v+total top (score Z mid)
  budget : p^(u-v)≤6^t
variable {Z : List (Level I)} {p t : Nat}

theorem levelBound (C : Certificate Z p t) (hp : 0<p) : p^cost (Z.map Level.gap)≤6^t := by
  have := layerCake (mid:=C.mid) C.ext
  have := C.crosses;have := C.normalized
  exact Nat.le_trans (Nat.pow_le_pow_right hp (by omega : cost (Z.map Level.gap)≤C.u-C.v)) C.budget

theorem frame (C : Certificate Z p t) (hp : 0<p)
    (dual : ∀ g∈Z.map Level.gap,g.high=g.low)
    (linked : ∀ g∈Z.map Level.gap,0<g.high+g.low) :
    p^(2*span (Z.map Level.gap))≤6^t :=
  Nat.le_trans (Nat.pow_le_pow_right hp (paired _ dual linked)) (levelBound C hp)

theorem scattered (C : Certificate Z p t) (hp : 0<p) (a : Nat)
    (s : sorted (Z.map Level.gap)) (splits : skipped (Z.map Level.gap)≤a-1) :
    p^span ((Z.map Level.gap).drop (a-1))≤6^t :=
  Nat.le_trans (Nat.pow_le_pow_right hp (trim _ s _ splits)) (levelBound C hp)
#print axioms frame
#print axioms scattered
end Frames39.Spread
