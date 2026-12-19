import Plus.Work69Orders
import Plus.Gate66CaseT50000
import Plus.Gate66MapT50000
import Plus.Gate66CaseT50010
import Plus.Work69WallT50011
import Plus.Gate66CaseT51000
import Plus.Gate66CaseT51010
import Plus.Gate66MapT51010
import Plus.Gate66CaseT51011
import Plus.Work69WallT51100
import Plus.Gate66CaseT51110
import Plus.Gate66CaseT51111
import Plus.Gate66MapT51111
open Poly HalfNet Net45 Ring65 Ring65.Shape
open Gate66
namespace Crown69

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def dataT50000 : List Cert :=
  [⟨2,-139314069504,[⟨26244,[1024,-4096,-28352,112608,238176,-968544,-648108,3088638,1065312,-4632957,-1458243,3268836,1205766,-855117,-322947,69984],7,1⟩]⟩]
theorem clearT50000 : ClearRow T5 ⟨false,false,false,false⟩ :=
  certRow (g:=gateT50000) (l:=dataT50000) (projectT50000 9) wallsT50000 (by decide +kernel)

theorem clearT50010 : ClearRow T5 ⟨false,false,true,false⟩ :=
  sieve (g:=gateT50010) wallsT50010 (by decide +kernel)

theorem clearT50011 : ClearRow T5 ⟨false,false,true,true⟩ :=
  sieve (g:=gateT50011) wallsT50011 (by decide +kernel)

theorem clearT51000 : ClearRow T5 ⟨true,false,false,false⟩ :=
  sieve (g:=gateT51000) wallsT51000 (by decide +kernel)

private def dataT51010 : List Cert :=
  [⟨0,-5832,[⟨729,[64,-768,-3648,61056,-21456,-1088640,1552608,1632960,-48276,-206064,-18468,5832],5,4⟩]⟩,
   ⟨0,-5832,[⟨729,[64,-768,-3648,61056,-12240,-1199232,1856736,1798848,-27540,-206064,-18468,5832],23,13⟩]⟩]
theorem clearT51010 : ClearRow T5 ⟨true,false,true,false⟩ :=
  certRow (g:=gateT51010) (l:=dataT51010) (projectT51010 9) wallsT51010 (by decide +kernel)

theorem clearT51011 : ClearRow T5 ⟨true,false,true,true⟩ :=
  sieve (g:=gateT51011) wallsT51011 (by decide +kernel)

theorem clearT51100 : ClearRow T5 ⟨true,true,false,false⟩ :=
  sieve (g:=gateT51100) wallsT51100 (by decide +kernel)

theorem clearT51110 : ClearRow T5 ⟨true,true,true,false⟩ :=
  sieve (g:=gateT51110) wallsT51110 (by decide +kernel)

private def dataT51111 : List Cert :=
  [⟨2,-139314069504,[⟨26244,[1024,-4096,-28352,112608,238176,-968544,-648108,3088638,1065312,-4632957,-1458243,3268836,1205766,-855117,-322947,69984],7,1⟩]⟩]
theorem clearT51111 : ClearRow T5 ⟨true,true,true,true⟩ :=
  certRow (g:=gateT51111) (l:=dataT51111) (projectT51111 9) wallsT51111 (by decide +kernel)

def rowsT5 : List (Shape × Flags) :=
  [(T5,⟨false,false,false,false⟩),
   (T5,⟨false,false,true,false⟩),
   (T5,⟨false,false,true,true⟩),
   (T5,⟨true,false,false,false⟩),
   (T5,⟨true,false,true,false⟩),
   (T5,⟨true,false,true,true⟩),
   (T5,⟨true,true,false,false⟩),
   (T5,⟨true,true,true,false⟩),
   (T5,⟨true,true,true,true⟩)]

theorem checkedT5 : Done rowsT5 := by
  intro q m
  simp only [rowsT5,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact clearT50000
  · exact clearT50010
  · exact clearT50011
  · exact clearT51000
  · exact clearT51010
  · exact clearT51011
  · exact clearT51100
  · exact clearT51110
  · exact clearT51111
#print axioms checkedT5
end Crown69
