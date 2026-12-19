import Plus.Work69Orders
import Plus.Gate66CaseT40000
import Plus.Gate66MapT40000
import Plus.Gate66CaseT40010
import Plus.Gate66CaseT40100
import Plus.Gate66CaseT40110
import Plus.Gate66CaseT40111
import Plus.Gate66CaseT41000
import Plus.Gate66CaseT41010
import Plus.Gate66MapT41010
import Plus.Gate66CaseT41011
import Plus.Gate66CaseT41100
import Plus.Gate66CaseT41110
import Plus.Gate66CaseT41111
import Plus.Gate66MapT41111
open Poly HalfNet Net45 Ring65 Ring65.Shape
open Gate66
namespace Crown69

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def dataT40000 : List Cert :=
  [⟨6,-1253826625536,[⟨729,[17152,-44608,-449060,524436,2613951,-1625310,-4920876,2393064,3370869,-1166400,-939600,102060,106191,16038],13,1⟩]⟩]
theorem clearT40000 : ClearRow T4 ⟨false,false,false,false⟩ :=
  certRow (g:=gateT40000) (l:=dataT40000) (projectT40000 9) wallsT40000 (by decide +kernel)

theorem clearT40010 : ClearRow T4 ⟨false,false,true,false⟩ :=
  sieve (g:=gateT40010) wallsT40010 (by decide +kernel)

theorem clearT40100 : ClearRow T4 ⟨false,true,false,false⟩ :=
  sieve (g:=gateT40100) wallsT40100 (by decide +kernel)

theorem clearT40110 : ClearRow T4 ⟨false,true,true,false⟩ :=
  sieve (g:=gateT40110) wallsT40110 (by decide +kernel)

theorem clearT40111 : ClearRow T4 ⟨false,true,true,true⟩ :=
  sieve (g:=gateT40111) wallsT40111 (by decide +kernel)

theorem clearT41000 : ClearRow T4 ⟨true,false,false,false⟩ :=
  sieve (g:=gateT41000) wallsT41000 (by decide +kernel)

private def dataT41010 : List Cert :=
  [⟨1,-20155392,[⟨6561,[128,-4928,59712,-141120,-1841184,9787536,221616,-44875296,3355992,53921700,-49572,-12386196,637146,287955],7,4⟩]⟩]
theorem clearT41010 : ClearRow T4 ⟨true,false,true,false⟩ :=
  certRow (g:=gateT41010) (l:=dataT41010) (projectT41010 9) wallsT41010 (by decide +kernel)

theorem clearT41011 : ClearRow T4 ⟨true,false,true,true⟩ :=
  sieve (g:=gateT41011) wallsT41011 (by decide +kernel)

theorem clearT41100 : ClearRow T4 ⟨true,true,false,false⟩ :=
  sieve (g:=gateT41100) wallsT41100 (by decide +kernel)

theorem clearT41110 : ClearRow T4 ⟨true,true,true,false⟩ :=
  sieve (g:=gateT41110) wallsT41110 (by decide +kernel)

private def dataT41111 : List Cert :=
  [⟨3,-52242776064,[⟨8748,[-2048,-13056,407040,-346736,-9238464,6648480,51007392,-37391400,-93766896,61439904,65895768,-34447599,-14541120,6809346,370332,-174231],17,12⟩]⟩]
theorem clearT41111 : ClearRow T4 ⟨true,true,true,true⟩ :=
  certRow (g:=gateT41111) (l:=dataT41111) (projectT41111 9) wallsT41111 (by decide +kernel)

def rowsT4 : List (Shape × Flags) :=
  [(T4,⟨false,false,false,false⟩),
   (T4,⟨false,false,true,false⟩),
   (T4,⟨false,true,false,false⟩),
   (T4,⟨false,true,true,false⟩),
   (T4,⟨false,true,true,true⟩),
   (T4,⟨true,false,false,false⟩),
   (T4,⟨true,false,true,false⟩),
   (T4,⟨true,false,true,true⟩),
   (T4,⟨true,true,false,false⟩),
   (T4,⟨true,true,true,false⟩),
   (T4,⟨true,true,true,true⟩)]

theorem checkedT4 : Done rowsT4 := by
  intro q m
  simp only [rowsT4,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact clearT40000
  · exact clearT40010
  · exact clearT40100
  · exact clearT40110
  · exact clearT40111
  · exact clearT41000
  · exact clearT41010
  · exact clearT41011
  · exact clearT41100
  · exact clearT41110
  · exact clearT41111
#print axioms checkedT4
end Crown69
