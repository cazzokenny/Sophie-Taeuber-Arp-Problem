import Plus.Work69Orders
import Plus.Gate66CaseP10101
import Plus.Gate66MapP10101
import Plus.Gate66CaseP11000
import Plus.Gate66CaseP11010
import Plus.Gate66MapP11010
import Plus.Gate66CaseP11100
import Plus.Gate66CaseP11101
open Poly HalfNet Net45 Ring65 Ring65.Shape
open Gate66
namespace Crown69

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def dataP10101 : List Cert :=
  [⟨6,5015306502144,[⟨729,[6,126,-463,-9570,-9078,56610,14058,-100062,59724,-11664],7,1⟩]⟩]
theorem clearP10101 : ClearRow P1 ⟨false,true,false,true⟩ :=
  certRow (g:=gateP10101) (l:=dataP10101) (projectP10101 9) wallsP10101 (by decide +kernel)

theorem clearP11000 : ClearRow P1 ⟨true,false,false,false⟩ :=
  sieve (g:=gateP11000) wallsP11000 (by decide +kernel)

private def dataP11010 : List Cert :=
  [⟨4,1671768834048,[⟨1458,[3,144,2212,11118,4686,-56610,-27234,86130,-12501,-10206],7,4⟩]⟩]
theorem clearP11010 : ClearRow P1 ⟨true,false,true,false⟩ :=
  certRow (g:=gateP11010) (l:=dataP11010) (projectP11010 9) wallsP11010 (by decide +kernel)

theorem clearP11100 : ClearRow P1 ⟨true,true,false,false⟩ :=
  sieve (g:=gateP11100) wallsP11100 (by decide +kernel)

theorem clearP11101 : ClearRow P1 ⟨true,true,false,true⟩ :=
  sieve (g:=gateP11101) wallsP11101 (by decide +kernel)

def rowsP1 : List (Shape × Flags) :=
  [(P1,⟨false,true,false,true⟩),
   (P1,⟨true,false,false,false⟩),
   (P1,⟨true,false,true,false⟩),
   (P1,⟨true,true,false,false⟩),
   (P1,⟨true,true,false,true⟩)]

theorem checkedP1 : Done rowsP1 := by
  intro q m
  simp only [rowsP1,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact clearP10101
  · exact clearP11000
  · exact clearP11010
  · exact clearP11100
  · exact clearP11101
#print axioms checkedP1
end Crown69
