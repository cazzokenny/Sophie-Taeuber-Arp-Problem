import Plus.ConeArea
/-! Recover the cyclic segment incidences from the actual vertices and
recover the face walks from rotations at all ten nodes. -/
namespace Orientation.Four
set_option maxHeartbeats 3000000
def tiles : List (List Pt) :=
  [[(11,0),(15,0),(1,14),(3,4)],[(1,14),(0,15),(0,1),(2,9)],
   [(0,1),(0,0),(11,0),(1,5)],[(1,5),(3,4),(2,9)]]
def runs : List (Pt × Pt) :=
  [((0,0),(15,0)),((15,0),(0,15)),((0,15),(0,0)),
   ((1,5),(11,0)),((3,4),(1,14)),((2,9),(0,1))]
def inRun (e : Pt × Pt) (v : Pt) : Bool :=
  let a := sub v e.1
  let b := sub v e.2
  decide (det a b=0 ∧ a.1*b.1+a.2*b.2 ≤ 0)
def marked (u v : Pt) :=
  runs.zipIdx.filterMap (fun (e,i) => if inRun e u && inRun e v then some i else none)
def edgeNames (f : List Pt) := f.zipWith marked (f.drop 1 ++ f.take 1)
def stars : List face :=
  [[6,8],[6,7],[7,8],[6,9,8],[6,7,9],[7,8,9]] ++ adjacent
def turns (f : face) : List (Nat × Nat × Nat) :=
  (darts f).zipWith (fun (a,b) c => (a,b,c)) (f.drop 2 ++ f.take 2)
def rotations : List (Nat × Nat × Nat) :=
  stars.zipIdx.flatMap (fun (ns,i) => (darts ns).map (fun (a,b) => (a,i,b)))
def walks := (outer::bounded).flatMap turns

theorem incidence :
    tiles.map edgeNames = adjacent.map (List.map (fun i => [i])) ∧
    (∀ s ∈ stars, s.Nodup) ∧ walks.Nodup ∧ rotations.Nodup ∧
    (∀ t ∈ rotations, t ∈ walks) ∧ (∀ t ∈ walks, t ∈ rotations) ∧
    (∀ i ∈ List.range 10, ∃ j ∈ outer, i=j ∨ (i,j) ∈ allDarts ∨
      ∃ k ∈ List.range 10, (i,k) ∈ allDarts ∧ (k,j) ∈ allDarts) := by decide +kernel

#print axioms incidence
end Orientation.Four
