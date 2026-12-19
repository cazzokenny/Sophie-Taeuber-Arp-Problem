import Plus.Gate66RunP11101
import Plus.Gate66Ends
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private theorem escapeP11101k17i0 : ¬gets 17 P1 ⟨true,true,false,true⟩ ⟨3,1,2,8,3⟩ := by
  apply exceptional (r:=[(1593,3230)]) (c:=⟨6,10947264512,[⟨3230,[-1593],0,0⟩,⟨1615,[1728,-2136,-1428],23,14⟩]⟩) (projectP11101 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  exact height1 p good q

theorem lastP11101k17 (m : w∈exP11101k17) : ¬gets 17 P1 ⟨true,true,false,true⟩ w := by
  simp only [exP11101k17,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl
  exact escapeP11101k17i0

end Gate66
