import Plus.Work69Orders
import Plus.Gate66CaseT20000
import Plus.Gate66MapT20000
import Plus.Work69WallT20010
import Plus.Gate66CaseT20011
import Plus.Gate66CaseT21000
import Plus.Gate66CaseT21010
import Plus.Gate66CaseT21011
import Plus.Gate66CaseT21111
import Plus.Gate66MapT21111
open Poly HalfNet Net45 Ring65 Ring65.Shape
open Gate66
namespace Crown69

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def dataT20000 : List Cert :=
  [⟨4,-6530347008,[⟨19683,[768,-36864,540928,-1970688,-7047360,35737344,29621376,-192075840,-45329328,392638752,27328752,-266238576,-36350856,47810736,13212396,1041012],7,6⟩]⟩]
theorem clearT20000 : ClearRow T2 ⟨false,false,false,false⟩ :=
  certRow (g:=gateT20000) (l:=dataT20000) (projectT20000 9) wallsT20000 (by decide +kernel)

theorem clearT20010 : ClearRow T2 ⟨false,false,true,false⟩ :=
  sieve (g:=gateT20010) wallsT20010 (by decide +kernel)

theorem clearT20011 : ClearRow T2 ⟨false,false,true,true⟩ :=
  sieve (g:=gateT20011) wallsT20011 (by decide +kernel)

theorem clearT21000 : ClearRow T2 ⟨true,false,false,false⟩ :=
  sieve (g:=gateT21000) wallsT21000 (by decide +kernel)

theorem clearT21010 : ClearRow T2 ⟨true,false,true,false⟩ :=
  sieve (g:=gateT21010) wallsT21010 (by decide +kernel)

theorem clearT21011 : ClearRow T2 ⟨true,false,true,true⟩ :=
  sieve (g:=gateT21011) wallsT21011 (by decide +kernel)

private def dataT21111 : List Cert :=
  [⟨6,626913312768,[⟨5832,[-240,7200,-43952,-29280,506028,-60912,-1871568,262116,2482353,-286740,-1144611,109836,93798],11,6⟩]⟩]
theorem clearT21111 : ClearRow T2 ⟨true,true,true,true⟩ :=
  certRow (g:=gateT21111) (l:=dataT21111) (projectT21111 9) wallsT21111 (by decide +kernel)

def rowsT2 : List (Shape × Flags) :=
  [(T2,⟨false,false,false,false⟩),
   (T2,⟨false,false,true,false⟩),
   (T2,⟨false,false,true,true⟩),
   (T2,⟨true,false,false,false⟩),
   (T2,⟨true,false,true,false⟩),
   (T2,⟨true,false,true,true⟩),
   (T2,⟨true,true,true,true⟩)]

theorem checkedT2 : Done rowsT2 := by
  intro q m
  simp only [rowsT2,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact clearT20000
  · exact clearT20010
  · exact clearT20011
  · exact clearT21000
  · exact clearT21010
  · exact clearT21011
  · exact clearT21111
#print axioms checkedT2
end Crown69
