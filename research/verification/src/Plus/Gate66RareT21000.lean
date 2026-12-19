import Plus.Gate66RunT21000
import Plus.Gate66Ends
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private theorem escapeT21000k10i0 : ¬gets 10 T2 ⟨true,false,false,false⟩ ⟨3,3,2,1,1⟩ := by
  apply exceptional (r:=[(1,1)]) (c:=⟨6,-419430400000,[⟨1,[-1],0,0⟩,⟨425,[810,-2970,-1353,8880,-580,-2300],23,21⟩]⟩) (projectT21000 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  exact height12 p good q

theorem lastT21000k10 (m : w∈exT21000k10) : ¬gets 10 T2 ⟨true,false,false,false⟩ w := by
  simp only [exT21000k10,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl
  exact escapeT21000k10i0

end Gate66
