import K7D037P0C0
import K7D037P0C2
import K7D037P0C3
import K7D037P0C4

open Linear78 Batch79
namespace Cases79.K7D037P0
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

open Cases79.K7D037Root

theorem passed : Closed layout 0 := by
  apply pieces (d:=2) (n:=5) (by decide +kernel)
  intro i h
  by_cases e : i<2
  · exact ⟨0,2,by omega,by omega,_,_,Cases79.K7D037P0C0.batch⟩
  by_cases e : i<3
  · exact ⟨2,1,by omega,by omega,_,_,Cases79.K7D037P0C2.batch⟩
  by_cases e : i<4
  · exact ⟨3,1,by omega,by omega,_,_,Cases79.K7D037P0C3.batch⟩
  by_cases e : i<5
  · exact ⟨4,1,by omega,by omega,_,_,Cases79.K7D037P0C4.batch⟩
  omega
#print axioms passed
end Cases79.K7D037P0
