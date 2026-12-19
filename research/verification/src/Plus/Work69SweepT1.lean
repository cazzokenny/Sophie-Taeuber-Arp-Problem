import Plus.Work69Orders
import Plus.Gate66CaseT10111
import Plus.Gate66CaseT11000
import Plus.Gate66MapT11000
import Plus.Gate66CaseT11001
import Plus.Gate66CaseT11100
import Plus.Gate66CaseT11101
import Plus.Gate66CaseT11111
open Poly HalfNet Net45 Ring65 Ring65.Shape
open Gate66
namespace Crown69

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

theorem clearT10111 : ClearRow T1 ⟨false,true,true,true⟩ :=
  sieve (g:=gateT10111) wallsT10111 (by decide +kernel)

private def dataT11000 : List Cert :=
  [⟨4,26121388032,[⟨5832,[-192,6912,-59776,-224064,3270336,733824,-41972544,34815312,89885376,-45579672,-31069008,4898880,2601801,240570],7,1⟩]⟩]
theorem clearT11000 : ClearRow T1 ⟨true,false,false,false⟩ :=
  certRow (g:=gateT11000) (l:=dataT11000) (projectT11000 9) wallsT11000 (by decide +kernel)

theorem clearT11001 : ClearRow T1 ⟨true,false,false,true⟩ :=
  sieve (g:=gateT11001) wallsT11001 (by decide +kernel)

theorem clearT11100 : ClearRow T1 ⟨true,true,false,false⟩ :=
  sieve (g:=gateT11100) wallsT11100 (by decide +kernel)

theorem clearT11101 : ClearRow T1 ⟨true,true,false,true⟩ :=
  sieve (g:=gateT11101) wallsT11101 (by decide +kernel)

theorem clearT11111 : ClearRow T1 ⟨true,true,true,true⟩ :=
  sieve (g:=gateT11111) wallsT11111 (by decide +kernel)

def rowsT1 : List (Shape × Flags) :=
  [(T1,⟨false,true,true,true⟩),
   (T1,⟨true,false,false,false⟩),
   (T1,⟨true,false,false,true⟩),
   (T1,⟨true,true,false,false⟩),
   (T1,⟨true,true,false,true⟩),
   (T1,⟨true,true,true,true⟩)]

theorem checkedT1 : Done rowsT1 := by
  intro q m
  simp only [rowsT1,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · exact clearT10111
  · exact clearT11000
  · exact clearT11001
  · exact clearT11100
  · exact clearT11101
  · exact clearT11111
#print axioms checkedT1
end Crown69
