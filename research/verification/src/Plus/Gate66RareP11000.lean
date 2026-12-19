import Plus.Gate66RunP11000
import Plus.Gate66Ends
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private theorem escapeP11000k17i0 : ¬gets 17 P1 ⟨true,false,false,false⟩ ⟨3,8,3,1,2⟩ := by
  apply exceptional (r:=[(1593,3230)]) (c:=⟨6,10947264512,[⟨3230,[-1593],0,0⟩,⟨1615,[1728,-2136,-1428],23,14⟩]⟩) (projectP11000 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  exact height0 p good q

theorem lastP11000k17 (m : w∈exP11000k17) : ¬gets 17 P1 ⟨true,false,false,false⟩ w := by
  simp only [exP11000k17,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl
  exact escapeP11000k17i0

end Gate66
