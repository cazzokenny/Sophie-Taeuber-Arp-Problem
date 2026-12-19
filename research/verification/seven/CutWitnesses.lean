import Wide1763
import Wide9707
import CheckRefinement
open Sparse97 Pack104
namespace Close105
set_option maxHeartbeats 500000000
set_option maxRecDepth 100000

/-- Values of the ordered area equations, with the dependent last row. -/
def evaluations (e : Entry) (x : Point) :=
  let ys := e.equations.map fun c => scalar c (triangle (variables e.ids x))
  ys ++ [-ys.sum]

def zeroRows (e : Entry) (x : Point) : List Nat :=
  let z := evaluations e x
  (List.range z.length).filter fun i => z[i]? == some 0

def coordinatesAt (u : List Rat) : Point := fun i => u[i]?.getD 0

def leftPoint := coordinatesAt [43/80,31/80,1/16,-43/80,0,-1/16,0]
def rightPoint := coordinatesAt [43/80,31/80,1/16,-43/80,1/16,0,0]

def PartialOnly (r : List Int) (x : Point) (l : List Nat) :=
  ∃e, parseEntry r=some e ∧ e.equations.length=7 ∧ e.strict=[] ∧
      zeroRows e x=l ∧ ∀y,¬Solution e y

theorem subrows {a : Plan} {r : List Int} {x : Point} {l : List Nat}
    (h : (parseEntry r).any (fun e => L105.check e a)=true)
    (p : (parseEntry r).any (fun e => e.equations.length==7 && e.strict.isEmpty &&
      zeroRows e x == l)=true) : PartialOnly r x l := by
  cases w : parseEntry r with
  | none => rw [w] at p;contradiction
  | some e =>
    rw [w] at h p
    simp only [Option.any_some,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at p
    exact ⟨e,w,p.1.1,p.1.2,p.2,impossible (L105.excludes (a:=a) h)⟩

theorem firstCut : PartialOnly Proposals.Eight1763.record leftPoint [0,1,2,5,6] :=
  subrows (a:=Proposals.Eight1763.instructions) Proposals.Eight1763.checked (by decide +kernel)

theorem secondCut : PartialOnly Proposals.Eight9707.record rightPoint [0,1,2,6,7] :=
  subrows (a:=Proposals.Eight9707.instructions) Proposals.Eight9707.checked (by decide +kernel)

#print axioms firstCut
#print axioms secondCut
end Close105
