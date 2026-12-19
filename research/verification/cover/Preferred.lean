import CatalogData
open Polygon72 Batch79
namespace Mirror95

def revId (r i : Nat) := if i=0 then 0 else if i<r then r-i else i
def row (r : Nat) (u : Word) := u.reverse.map (revId r)

/-- The new pin is free. Choosing the first two entries reproduces
the convention of the original direction generator. -/
def opposite (z : Disk) : Disk :=
  let a := row z.r z.first
  ⟨z.r,z.k,(a.headD 0,a.tail.headD 0),a,z.rest.map (row z.r)⟩

def keep (base D : List Disk) (z : Disk) :=
  decide (z∈base) || !(decide (opposite z∈base) && decide (opposite z∈D))

def selected (base D : List Disk) := D.filter (keep base D)


def parseDisk (s : String) : Option Disk := do
  let k::r::l::ls := s.splitOn " " | none
  let word (s : String) := s.toList.map fun c => c.toNat-48
  let w := word l
  let x::y::_ := w | none
  return ⟨← r.toNat?,← k.toNat?,(x,y),w,ls.map word⟩

def readDisks (text : String) := (text.splitOn "\n").filterMap parseDisk

end Mirror95
