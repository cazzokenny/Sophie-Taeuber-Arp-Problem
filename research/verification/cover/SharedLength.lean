import BoundaryUnits

open Poly hiding L R step
open HalfNet hiding start
open HalfNet.D Net45 Dual69 Turn73

namespace Balance93
set_option maxHeartbeats 2800000
variable {s : Int} {ps : List Box} {p q : Box} {v w : V} {d : D}

/-- Length covered by the indicated neighbour. Each unit is charged
once, also when a straight side is split among many neighbours. -/
noncomputable def weight (p q : Box) (d : D) :=
  tot (units p d) fun v => tag (q.has (B v d))

theorem asPairs (g : Division (hex s) ps) (m : p∈ps) (n : q∈ps) (d : D) :
    weight p q d = tot (units p d) (fun v =>
      tot (units q (rev d)) (fun w => tag (step v d=w))) := by
  apply changeTot
  intro v i
  rw [Net45.delta (unitsNodup _ _)]
  exact congrArg tag (propext (seam g m n ((unitIff (g.ok _ m)).mp i)))

theorem shared (g : Division (hex s) ps) (m : p∈ps) (n : q∈ps) (d : D) :
    weight p q d=weight q p (rev d) := by
  rw [asPairs g m n,asPairs g n m,Net45.flipDir,swapTot]
  apply changeTot;intro w _
  apply changeTot;intro v _
  apply congrArg tag;apply propext
  constructor
  · rintro rfl;exact reversePoint _ _
  rintro rfl;simpa only [Net45.flipDir] using reversePoint w (rev d)

theorem positive (p q : Box) (d : D) : 0≤weight p q d := by
  rw [←zeroTot (units p d)]
  apply minTot
  intro _ _
  unfold tag;split <;> decide

theorem charged (g : Division (hex s) ps) (m : p∈ps) (w : weight p q d≠0) :
    ∃v,sideAt p v d ∧ q.has (B v d) := by
  apply Classical.byContradiction
  intro t
  apply w
  rw [←zeroTot (units p d)]
  apply changeTot
  intro v i
  apply no;intro y
  exact t ⟨v,(unitIff (g.ok _ m)).mp i,y⟩

theorem allShares (g : Division (hex s) ps) (p : Box) (d : D) :
    tot ps (fun q => weight p q d) =
    tot (units p d) (fun v => tag (∃q∈ps,q.has (B v d))) := by
  unfold weight
  rw [swapTot]
  apply changeTot
  intro v _
  exact once g.nodup _ (fun _ a _ b => g.one a b)

theorem limit (g : Division (hex s) ps) (m : p∈ps) (d : D) :
    tot ps (fun q => weight p q d) ≤ length p d := by
  rw [allShares g,←size (g.ok _ m),←oneTot]
  apply minTot
  intro _ _
  unfold tag;split <;> decide

theorem internal (g : Division (hex s) ps) (m : p∈ps) (u : H p d<s) :
    tot ps (fun q => weight p q d) = length p d := by
  rw [allShares g,←size (g.ok _ m),←oneTot]
  apply changeTot
  intro v i
  exact yes (g.get (inside (g.sub m) ((unitIff (g.ok _ m)).mp i) u))

#print axioms shared
#print axioms internal
end Balance93
