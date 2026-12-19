import Plus.Gate66Slices
import Plus.Gate66CaseT40111
import Plus.Gate66MapT40111
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
variable {k : Nat} {s a b c d : Int} {w : Five}

def exT40111k10 : List Five := []

private def wsT40111k10b0 : List Five :=
  []
private def certT40111k10b0 : List Cert :=
  []

private theorem doneT40111k10b0 : Sift 10 T4 ⟨false,true,true,true⟩ exT40111k10 wsT40111k10b0 :=
  stripValid (projectT40111 10) (cs:=certT40111k10b0) (by decide +kernel)

private theorem partitionT40111k10 : passT40111 10 = wsT40111k10b0 := by
  decide +kernel

theorem sweepT40111k10 (m : w∈orders 10) (g : gets 10 T4 ⟨false,true,true,true⟩ w) :
    w∈exT40111k10 :=
  together (fun h => wallsT40111 h) doneT40111k10b0 partitionT40111k10 m g

def exT40111k11 : List Five := []

private def wsT40111k11b0 : List Five :=
  []
private def certT40111k11b0 : List Cert :=
  []

private theorem doneT40111k11b0 : Sift 11 T4 ⟨false,true,true,true⟩ exT40111k11 wsT40111k11b0 :=
  stripValid (projectT40111 11) (cs:=certT40111k11b0) (by decide +kernel)

private theorem partitionT40111k11 : passT40111 11 = wsT40111k11b0 := by
  decide +kernel

theorem sweepT40111k11 (m : w∈orders 11) (g : gets 11 T4 ⟨false,true,true,true⟩ w) :
    w∈exT40111k11 :=
  together (fun h => wallsT40111 h) doneT40111k11b0 partitionT40111k11 m g

def exT40111k13 : List Five := []

private def wsT40111k13b0 : List Five :=
  []
private def certT40111k13b0 : List Cert :=
  []

private theorem doneT40111k13b0 : Sift 13 T4 ⟨false,true,true,true⟩ exT40111k13 wsT40111k13b0 :=
  stripValid (projectT40111 13) (cs:=certT40111k13b0) (by decide +kernel)

private theorem partitionT40111k13 : passT40111 13 = wsT40111k13b0 := by
  decide +kernel

theorem sweepT40111k13 (m : w∈orders 13) (g : gets 13 T4 ⟨false,true,true,true⟩ w) :
    w∈exT40111k13 :=
  together (fun h => wallsT40111 h) doneT40111k13b0 partitionT40111k13 m g

def exT40111k17 : List Five := []

private def wsT40111k17b0 : List Five :=
  [⟨1,5,9,1,1⟩,⟨1,6,8,1,1⟩]
private def certT40111k17b0 : List Cert :=
  [⟨3,80494592,[⟨105046700288,[4478976,6158592,-505377792,-554961456,16537483584,18645020640,-202232785536,-176893573032,1164378641760,603701068248,-3194834601312,-590132241675,3505643971284,41692680948,-1141610463424],5,2⟩]⟩,
   ⟨3,80494592,[⟨136,[-24,-15],13,11⟩,⟨772402208,[-186624,93312,20081520,-9253440,-578604384,73410624,5379637896,-573052320,-19330611192,2676012840,24067327839,-2709087156,-8138620324],5,2⟩]⟩]

private theorem doneT40111k17b0 : Sift 17 T4 ⟨false,true,true,true⟩ exT40111k17 wsT40111k17b0 :=
  stripValid (projectT40111 17) (cs:=certT40111k17b0) (by decide +kernel)

private theorem partitionT40111k17 : passT40111 17 = wsT40111k17b0 := by
  decide +kernel

theorem sweepT40111k17 (m : w∈orders 17) (g : gets 17 T4 ⟨false,true,true,true⟩ w) :
    w∈exT40111k17 :=
  together (fun h => wallsT40111 h) doneT40111k17b0 partitionT40111k17 m g
#print axioms sweepT40111k17
end Gate66
