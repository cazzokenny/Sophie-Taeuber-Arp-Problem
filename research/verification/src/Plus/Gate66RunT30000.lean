import Plus.Gate66Slices
import Plus.Gate66CaseT30000
import Plus.Gate66MapT30000
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
variable {k : Nat} {s a b c d : Int} {w : Five}

def exT30000k10 : List Five := []

private def wsT30000k10b0 : List Five :=
  []
private def certT30000k10b0 : List Cert :=
  []

private theorem doneT30000k10b0 : Sift 10 T3 ⟨false,false,false,false⟩ exT30000k10 wsT30000k10b0 :=
  stripValid (projectT30000 10) (cs:=certT30000k10b0) (by decide +kernel)

private theorem partitionT30000k10 : passT30000 10 = wsT30000k10b0 := by
  decide +kernel

theorem sweepT30000k10 (m : w∈orders 10) (g : gets 10 T3 ⟨false,false,false,false⟩ w) :
    w∈exT30000k10 :=
  together (fun h => wallsT30000 h) doneT30000k10b0 partitionT30000k10 m g

def exT30000k11 : List Five := []

private def wsT30000k11b0 : List Five :=
  []
private def certT30000k11b0 : List Cert :=
  []

private theorem doneT30000k11b0 : Sift 11 T3 ⟨false,false,false,false⟩ exT30000k11 wsT30000k11b0 :=
  stripValid (projectT30000 11) (cs:=certT30000k11b0) (by decide +kernel)

private theorem partitionT30000k11 : passT30000 11 = wsT30000k11b0 := by
  decide +kernel

theorem sweepT30000k11 (m : w∈orders 11) (g : gets 11 T3 ⟨false,false,false,false⟩ w) :
    w∈exT30000k11 :=
  together (fun h => wallsT30000 h) doneT30000k11b0 partitionT30000k11 m g

def exT30000k13 : List Five := []

private def wsT30000k13b0 : List Five :=
  []
private def certT30000k13b0 : List Cert :=
  []

private theorem doneT30000k13b0 : Sift 13 T3 ⟨false,false,false,false⟩ exT30000k13 wsT30000k13b0 :=
  stripValid (projectT30000 13) (cs:=certT30000k13b0) (by decide +kernel)

private theorem partitionT30000k13 : passT30000 13 = wsT30000k13b0 := by
  decide +kernel

theorem sweepT30000k13 (m : w∈orders 13) (g : gets 13 T3 ⟨false,false,false,false⟩ w) :
    w∈exT30000k13 :=
  together (fun h => wallsT30000 h) doneT30000k13b0 partitionT30000k13 m g

def exT30000k17 : List Five := []

private def wsT30000k17b0 : List Five :=
  []
private def certT30000k17b0 : List Cert :=
  []

private theorem doneT30000k17b0 : Sift 17 T3 ⟨false,false,false,false⟩ exT30000k17 wsT30000k17b0 :=
  stripValid (projectT30000 17) (cs:=certT30000k17b0) (by decide +kernel)

private theorem partitionT30000k17 : passT30000 17 = wsT30000k17b0 := by
  decide +kernel

theorem sweepT30000k17 (m : w∈orders 17) (g : gets 17 T3 ⟨false,false,false,false⟩ w) :
    w∈exT30000k17 :=
  together (fun h => wallsT30000 h) doneT30000k17b0 partitionT30000k17 m g
#print axioms sweepT30000k17
end Gate66
