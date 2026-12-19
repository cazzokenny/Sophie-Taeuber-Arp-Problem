import MirrorSearch

open Batch79 Atlas91 Motion94 Poly
namespace Mirror95
set_option maxRecDepth 65536
set_option maxHeartbeats 5500000

def seeds9 := readDisks (include_str "../linear/all9.txt")
def original9 := readDisks (include_str "../linear/ordered9.txt")

/-- The inputs affect the choice of order. Totality follows from
the orbit construction and the checked geometric reflection. -/
def basis9 := compactList 9 original9 seeds9

theorem reduceNine {s : Int} {ps : List Box} (g : Dissection s 9 ps) :
    ∃z∈basis9,Admits s 9 ps z :=
  quotient (by unfold Floor69.Range;decide) g original9 seeds9

#print axioms reduceNine
end Mirror95
