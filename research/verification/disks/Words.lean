import Plus.GridDisk
namespace Disk71
open Screen.Disk
def labels (t : Face) := [t.1,t.2.1,t.2.2]
end Disk71

namespace Polygon72
open Disk71 Screen.Disk

abbrev Word := List Nat
abbrev MapWords := List Word

def pairs {α : Type} : List α → List (α×α)
  | x::y::r => (x,y)::pairs (y::r)
  | _ => []

def fan : Word → Faces
  | x::l => (pairs l).map fun p => (x,p.1,p.2)
  | [] => []

def rotations (t : Face) : Faces :=
  [t,(t.2.1,t.2.2,t.1),(t.2.2,t.1,t.2.1)]

/-- Preserve the orientation when moving the smallest vertex to the front. -/
def key (t : Face) : Face :=
  let (a,b,d) := t
  if a≤b ∧ a≤d then (a,b,d) else if b≤d then (b,d,a) else (d,a,b)

def keys (u : Word) := (fan u).map key

def reach (R : Faces) : Nat → Nat → Nat → MapWords
  | 0,_,b => [[b]]
  | n+1,a,b => [[b]] ++ R.flatMap (fun t =>
      if t.1=a ∧ t.2.1=b then (reach R n a t.2.2).map (b::·) else [])

/-- A candidate starts with one rotated triangle. At most three more
triangles can be added around its first vertex. -/
def oriented (F : Faces) : MapWords :=
  let allDirs := F.flatMap rotations
  allDirs.flatMap fun t =>
    (reach allDirs 3 t.1 t.2.2).map (fun l => t.1::t.2.1::l)

def validWord : Word → Bool
  | [] => true
  | a::l => !l.contains a && validWord l

def removeFan (u : Word) (F : Faces) : Faces :=
  F.filter (fun t => !(keys u).contains t)

def accepts (t : Face) (F : Faces) (u : Word) : Bool :=
  (keys u).contains t && (keys u).all (fun z => F.contains z)

/-- A triangular fan may use any one of its three vertices as center. -/
def normalize : Word → Word
  | [a,b,d] => labels (key (a,b,d))
  | u => u

def options (F : Faces) : MapWords :=
  (F.map fun t => labels (key t)) ++ ((oriented F).filter fun u => decide (4≤u.length) && validWord u)

def enough (r k : Nat) (m : MapWords) : Bool :=
  (List.range k).all fun i => i<r || decide (4≤(m.filter (fun u => u.contains i)).length)

/-- Cover the first remaining triangle. The degree test uses all remaining
triangles separately, an upper bound on the final incidence count. -/
def cover (r k : Nat) (available : MapWords) : Nat → Faces → MapWords → List MapWords
  | _,[],pre => if enough r k pre then [pre] else []
  | 0,_::_,_ => []
  | n+1,t::F,pre =>
    if enough r k (pre++(t::F).map labels) then
      available.flatMap fun w =>
        if accepts t (t::F) w then cover r k available n (removeFan w (t::F)) (w::pre)
        else []
    else []

def coarsen (r k : Nat) (F : Faces) :=
  cover r k (options F) F.length (F.map key) []

def candidates (r k : Nat) : List MapWords :=
  ((gen (r+2*(k-r)-2) r (k-r)).filter (fun F => enough r k (F.map labels))).flatMap (coarsen r k)

end Polygon72
