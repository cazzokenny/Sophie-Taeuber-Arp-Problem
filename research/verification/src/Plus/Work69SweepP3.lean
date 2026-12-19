import Plus.Work69Orders
import Plus.Gate66CaseP30000
import Plus.Gate66MapP30000
import Plus.Gate66CaseP30001
import Plus.Gate66CaseP30010
import Plus.Gate66CaseP30011
import Plus.Gate66CaseP31000
import Plus.Gate66CaseP31001
import Plus.Gate66MapP31001
import Plus.Gate66CaseP31010
import Plus.Gate66CaseP31011
import Plus.Gate66CaseP31100
import Plus.Gate66CaseP31101
import Plus.Gate66CaseP31110
import Plus.Gate66CaseP31111
import Plus.Gate66MapP31111
open Poly HalfNet Net45 Ring65 Ring65.Shape
open Gate66
namespace Crown69

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def dataP30000 : List Cert :=
  [⟨4,-417942208512,[⟨6718464,[12,-576,8332,-25860,-170313,725130,1161216,-5800572,-2848176,18237312,1296000,-20357568,-373248],5,4⟩]⟩]
theorem clearP30000 : ClearRow P3 ⟨false,false,false,false⟩ :=
  certRow (g:=gateP30000) (l:=dataP30000) (projectP30000 9) wallsP30000 (by decide +kernel)

theorem clearP30001 : ClearRow P3 ⟨false,false,false,true⟩ :=
  sieve (g:=gateP30001) wallsP30001 (by decide +kernel)

theorem clearP30010 : ClearRow P3 ⟨false,false,true,false⟩ :=
  sieve (g:=gateP30010) wallsP30010 (by decide +kernel)

theorem clearP30011 : ClearRow P3 ⟨false,false,true,true⟩ :=
  sieve (g:=gateP30011) wallsP30011 (by decide +kernel)

theorem clearP31000 : ClearRow P3 ⟨true,false,false,false⟩ :=
  sieve (g:=gateP31000) wallsP31000 (by decide +kernel)

private def dataP31001 : List Cert :=
  [⟨5,10077696,[⟨27,[306,1007,-1992,-87,954,-171,-108],5,3⟩]⟩,
   ⟨5,10077696,[⟨27,[306,1007,-1992,-87,954,-171,-108],5,3⟩]⟩]
theorem clearP31001 : ClearRow P3 ⟨true,false,false,true⟩ :=
  certRow (g:=gateP31001) (l:=dataP31001) (projectP31001 9) wallsP31001 (by decide +kernel)

theorem clearP31010 : ClearRow P3 ⟨true,false,true,false⟩ :=
  sieve (g:=gateP31010) wallsP31010 (by decide +kernel)

theorem clearP31011 : ClearRow P3 ⟨true,false,true,true⟩ :=
  sieve (g:=gateP31011) wallsP31011 (by decide +kernel)

theorem clearP31100 : ClearRow P3 ⟨true,true,false,false⟩ :=
  sieve (g:=gateP31100) wallsP31100 (by decide +kernel)

theorem clearP31101 : ClearRow P3 ⟨true,true,false,true⟩ :=
  sieve (g:=gateP31101) wallsP31101 (by decide +kernel)

theorem clearP31110 : ClearRow P3 ⟨true,true,true,false⟩ :=
  sieve (g:=gateP31110) wallsP31110 (by decide +kernel)

private def dataP31111 : List Cert :=
  [⟨6,2507653251072,[⟨746496,[-60,1800,-10556,-17940,180885,29448,-1041012,137376,2483568,-362880,-2420928,124416],19,4⟩]⟩]
theorem clearP31111 : ClearRow P3 ⟨true,true,true,true⟩ :=
  certRow (g:=gateP31111) (l:=dataP31111) (projectP31111 9) wallsP31111 (by decide +kernel)

def rowsP3 : List (Shape × Flags) :=
  [(P3,⟨false,false,false,false⟩),
   (P3,⟨false,false,false,true⟩),
   (P3,⟨false,false,true,false⟩),
   (P3,⟨false,false,true,true⟩),
   (P3,⟨true,false,false,false⟩),
   (P3,⟨true,false,false,true⟩),
   (P3,⟨true,false,true,false⟩),
   (P3,⟨true,false,true,true⟩),
   (P3,⟨true,true,false,false⟩),
   (P3,⟨true,true,false,true⟩),
   (P3,⟨true,true,true,false⟩),
   (P3,⟨true,true,true,true⟩)]

theorem checkedP3 : Done rowsP3 := by
  intro q m
  simp only [rowsP3,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact clearP30000
  · exact clearP30001
  · exact clearP30010
  · exact clearP30011
  · exact clearP31000
  · exact clearP31001
  · exact clearP31010
  · exact clearP31011
  · exact clearP31100
  · exact clearP31101
  · exact clearP31110
  · exact clearP31111
#print axioms checkedP3
end Crown69
