import Plus.Gate66Slices
import Plus.Gate66CaseT31011
import Plus.Gate66MapT31011
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
variable {k : Nat} {s a b c d : Int} {w : Five}

def exT31011k10 : List Five := []

private def wsT31011k10b0 : List Five :=
  []
private def certT31011k10b0 : List Cert :=
  []

private theorem doneT31011k10b0 : Sift 10 T3 ⟨true,false,true,true⟩ exT31011k10 wsT31011k10b0 :=
  stripValid (projectT31011 10) (cs:=certT31011k10b0) (by decide +kernel)

private theorem partitionT31011k10 : passT31011 10 = wsT31011k10b0 := by
  decide +kernel

theorem sweepT31011k10 (m : w∈orders 10) (g : gets 10 T3 ⟨true,false,true,true⟩ w) :
    w∈exT31011k10 :=
  together (fun h => wallsT31011 h) doneT31011k10b0 partitionT31011k10 m g

def exT31011k11 : List Five := []

private def wsT31011k11b0 : List Five :=
  []
private def certT31011k11b0 : List Cert :=
  []

private theorem doneT31011k11b0 : Sift 11 T3 ⟨true,false,true,true⟩ exT31011k11 wsT31011k11b0 :=
  stripValid (projectT31011 11) (cs:=certT31011k11b0) (by decide +kernel)

private theorem partitionT31011k11 : passT31011 11 = wsT31011k11b0 := by
  decide +kernel

theorem sweepT31011k11 (m : w∈orders 11) (g : gets 11 T3 ⟨true,false,true,true⟩ w) :
    w∈exT31011k11 :=
  together (fun h => wallsT31011 h) doneT31011k11b0 partitionT31011k11 m g

def exT31011k13 : List Five := []

private def wsT31011k13b0 : List Five :=
  []
private def certT31011k13b0 : List Cert :=
  []

private theorem doneT31011k13b0 : Sift 13 T3 ⟨true,false,true,true⟩ exT31011k13 wsT31011k13b0 :=
  stripValid (projectT31011 13) (cs:=certT31011k13b0) (by decide +kernel)

private theorem partitionT31011k13 : passT31011 13 = wsT31011k13b0 := by
  decide +kernel

theorem sweepT31011k13 (m : w∈orders 13) (g : gets 13 T3 ⟨true,false,true,true⟩ w) :
    w∈exT31011k13 :=
  together (fun h => wallsT31011 h) doneT31011k13b0 partitionT31011k13 m g

def exT31011k17 : List Five := []

private def wsT31011k17b0 : List Five :=
  [⟨1,5,9,1,1⟩,⟨1,6,8,1,1⟩]
private def certT31011k17b0 : List Cert :=
  [⟨3,73984,[⟨2839714,[-46656,-7776,749088,33048,-3995136,-93636,9197136,265302,-9020268,-250563],5,4⟩]⟩,
   ⟨3,73984,[⟨2839714,[-46656,7776,749088,-121176,-3995136,468180,9197136,-619038,-9020268,250563],5,4⟩]⟩]

private theorem doneT31011k17b0 : Sift 17 T3 ⟨true,false,true,true⟩ exT31011k17 wsT31011k17b0 :=
  stripValid (projectT31011 17) (cs:=certT31011k17b0) (by decide +kernel)

private theorem partitionT31011k17 : passT31011 17 = wsT31011k17b0 := by
  decide +kernel

theorem sweepT31011k17 (m : w∈orders 17) (g : gets 17 T3 ⟨true,false,true,true⟩ w) :
    w∈exT31011k17 :=
  together (fun h => wallsT31011 h) doneT31011k17b0 partitionT31011k17 m g
#print axioms sweepT31011k17
end Gate66
