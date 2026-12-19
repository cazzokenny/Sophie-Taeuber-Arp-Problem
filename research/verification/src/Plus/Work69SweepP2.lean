import Plus.Work69Orders
import Plus.Gate66CaseP20000
import Plus.Gate66CaseP20001
import Plus.Gate66CaseP20100
import Plus.Gate66MapP20100
import Plus.Gate66CaseP20101
import Plus.Gate66CaseP21000
import Plus.Gate66MapP21000
import Plus.Gate66CaseP21001
import Plus.Gate66CaseP21010
import Plus.Gate66CaseP21011
import Plus.Gate66MapP21011
open Poly HalfNet Net45 Ring65 Ring65.Shape
open Gate66
namespace Crown69

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

theorem clearP20000 : ClearRow P2 ⟨false,false,false,false⟩ :=
  sieve (g:=gateP20000) wallsP20000 (by decide +kernel)

theorem clearP20001 : ClearRow P2 ⟨false,false,false,true⟩ :=
  sieve (g:=gateP20001) wallsP20001 (by decide +kernel)

private def dataP20100 : List Cert :=
  [⟨4,417942208512,[⟨18,[-1,-12,45],17,1⟩,⟨57888,[-12,-288,-1000,8544,35433,-18900,-105660],23,15⟩]⟩]
theorem clearP20100 : ClearRow P2 ⟨false,true,false,false⟩ :=
  certRow (g:=gateP20100) (l:=dataP20100) (projectP20100 9) wallsP20100 (by decide +kernel)

theorem clearP20101 : ClearRow P2 ⟨false,true,false,true⟩ :=
  sieve (g:=gateP20101) wallsP20101 (by decide +kernel)

private def dataP21000 : List Cert :=
  [⟨8,-104485552128,[⟨54,[-2448,-4438,15327,-7230,-2898,2862,-693],7,3⟩]⟩]
theorem clearP21000 : ClearRow P2 ⟨true,false,false,false⟩ :=
  certRow (g:=gateP21000) (l:=dataP21000) (projectP21000 9) wallsP21000 (by decide +kernel)

theorem clearP21001 : ClearRow P2 ⟨true,false,false,true⟩ :=
  sieve (g:=gateP21001) wallsP21001 (by decide +kernel)

theorem clearP21010 : ClearRow P2 ⟨true,false,true,false⟩ :=
  sieve (g:=gateP21010) wallsP21010 (by decide +kernel)

private def dataP21011 : List Cert :=
  [⟨6,3761479876608,[⟨3888,[-24,456,916,-27832,-14492,426888,-62556,-1562544,16974,822150,-172989,-30456],29,15⟩]⟩]
theorem clearP21011 : ClearRow P2 ⟨true,false,true,true⟩ :=
  certRow (g:=gateP21011) (l:=dataP21011) (projectP21011 9) wallsP21011 (by decide +kernel)

def rowsP2 : List (Shape × Flags) :=
  [(P2,⟨false,false,false,false⟩),
   (P2,⟨false,false,false,true⟩),
   (P2,⟨false,true,false,false⟩),
   (P2,⟨false,true,false,true⟩),
   (P2,⟨true,false,false,false⟩),
   (P2,⟨true,false,false,true⟩),
   (P2,⟨true,false,true,false⟩),
   (P2,⟨true,false,true,true⟩)]

theorem checkedP2 : Done rowsP2 := by
  intro q m
  simp only [rowsP2,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact clearP20000
  · exact clearP20001
  · exact clearP20100
  · exact clearP20101
  · exact clearP21000
  · exact clearP21001
  · exact clearP21010
  · exact clearP21011
#print axioms checkedP2
end Crown69
