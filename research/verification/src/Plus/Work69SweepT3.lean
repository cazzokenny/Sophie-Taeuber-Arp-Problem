import Plus.Work69Orders
import Plus.Gate66CaseT30000
import Plus.Gate66CaseT30100
import Plus.Gate66MapT30100
import Plus.Gate66CaseT30101
import Plus.Gate66CaseT31000
import Plus.Gate66MapT31000
import Plus.Gate66CaseT31010
import Plus.Gate66CaseT31011
import Plus.Gate66CaseT31100
import Plus.Gate66CaseT31101
import Plus.Gate66CaseT31110
import Plus.Gate66CaseT31111
open Poly HalfNet Net45 Ring65 Ring65.Shape
open Gate66
namespace Crown69

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

theorem clearT30000 : ClearRow T3 ⟨false,false,false,false⟩ :=
  sieve (g:=gateT30000) wallsT30000 (by decide +kernel)

private def dataT30100 : List Cert :=
  [⟨0,-8748,[⟨19683,[-128,-3072,-2496,119808,34272,-905472,-5616,2446848,-183384,-2846016,265356,1353024,-132678,-174960],7,6⟩]⟩]
theorem clearT30100 : ClearRow T3 ⟨false,true,false,false⟩ :=
  certRow (g:=gateT30100) (l:=dataT30100) (projectT30100 9) wallsT30100 (by decide +kernel)

theorem clearT30101 : ClearRow T3 ⟨false,true,false,true⟩ :=
  sieve (g:=gateT30101) wallsT30101 (by decide +kernel)

private def dataT31000 : List Cert :=
  [⟨4,-967458816,[⟨1944,[-1072,-2304,56736,97776,-568008,-154872,382536,19764,-58563,486],5,4⟩]⟩]
theorem clearT31000 : ClearRow T3 ⟨true,false,false,false⟩ :=
  certRow (g:=gateT31000) (l:=dataT31000) (projectT31000 9) wallsT31000 (by decide +kernel)

theorem clearT31010 : ClearRow T3 ⟨true,false,true,false⟩ :=
  sieve (g:=gateT31010) wallsT31010 (by decide +kernel)

theorem clearT31011 : ClearRow T3 ⟨true,false,true,true⟩ :=
  sieve (g:=gateT31011) wallsT31011 (by decide +kernel)

theorem clearT31100 : ClearRow T3 ⟨true,true,false,false⟩ :=
  sieve (g:=gateT31100) wallsT31100 (by decide +kernel)

theorem clearT31101 : ClearRow T3 ⟨true,true,false,true⟩ :=
  sieve (g:=gateT31101) wallsT31101 (by decide +kernel)

theorem clearT31110 : ClearRow T3 ⟨true,true,true,false⟩ :=
  sieve (g:=gateT31110) wallsT31110 (by decide +kernel)

theorem clearT31111 : ClearRow T3 ⟨true,true,true,true⟩ :=
  sieve (g:=gateT31111) wallsT31111 (by decide +kernel)

def rowsT3 : List (Shape × Flags) :=
  [(T3,⟨false,false,false,false⟩),
   (T3,⟨false,true,false,false⟩),
   (T3,⟨false,true,false,true⟩),
   (T3,⟨true,false,false,false⟩),
   (T3,⟨true,false,true,false⟩),
   (T3,⟨true,false,true,true⟩),
   (T3,⟨true,true,false,false⟩),
   (T3,⟨true,true,false,true⟩),
   (T3,⟨true,true,true,false⟩),
   (T3,⟨true,true,true,true⟩)]

theorem checkedT3 : Done rowsT3 := by
  intro q m
  simp only [rowsT3,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact clearT30000
  · exact clearT30100
  · exact clearT30101
  · exact clearT31000
  · exact clearT31010
  · exact clearT31011
  · exact clearT31100
  · exact clearT31101
  · exact clearT31110
  · exact clearT31111
#print axioms checkedT3
end Crown69
