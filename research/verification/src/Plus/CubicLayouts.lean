import Plus.CubicApart
open Poly
namespace Three.Seams
/- Canonical descriptions, once classification by supporting lines has
been established. Counts in this module alone are combinatorial. -/
inductive Key where
  | strips (axis : Bool)
  | side (axis far slope : Bool)
  | tips
  | tip (far axis : Bool)
  | fork (turned : Bool)
deriving DecidableEq, Repr

def straight (a s : Bool) (b : Fin 3) : Key :=
  if b=0 then .strips a else .side a s (b==1)
def corner (s : Bool) (b : Fin 3) : Key :=
  if b=0 then .tips else .tip s (b==1)

def bits := [false,true]
def dirs : List (Fin 3) := [0,1,2]
def sides := bits.flatMap fun a => bits.flatMap fun s => dirs.map (straight a s)
def angles := bits.flatMap fun s => dirs.map (corner s)
def forms := (sides++angles++bits.map Key.fork).eraseDups

/-- Comparison between two individually perfect local choices. For the
mixed case one needs degree separation. For two forks one needs recovery
of the frame. Those geometric requirements are separate from the count. -/
def distinct (same : Bool) : Key → Key → Bool
  | .tip .., .fork .. | .fork .., .tip .. => true
  | .fork .., .fork .. => !same
  | _,_ => false
def simultaneous (same : Bool) :=
  (forms.flatMap (fun a => forms.map (fun b => (a,b)))).filter
    fun t => distinct same t.1 t.2

set_option maxHeartbeats 2000000
theorem histories : sides.length=12 ∧ sides.eraseDups.length=10 ∧
    angles.length=6 ∧ angles.eraseDups.length=5 ∧ forms.length=17 ∧ forms.Nodup ∧
    (simultaneous true).length=16 ∧ (simultaneous false).length=20 := by decide +kernel

theorem totals {p : Nat} (hp : IsPrime p) (lo : 11≤p) :
    (simultaneous (decide (first (p/3) p=second (p/3) p))).length =
      if p=11 then 16 else 20 := by
  have e := apart (counts hp lo)
  by_cases l : p=11
  · rw [if_pos l,decide_eq_true (e.mpr l)];exact histories.2.2.2.2.2.2.1
  rw [if_neg l,decide_eq_false (fun h => l (e.mp h))];exact histories.2.2.2.2.2.2.2
#print axioms totals
end Three.Seams
