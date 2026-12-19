import K7D037P3C0
import K7D037P3C2
import K7D037P3C3

open Linear78 Batch79
namespace Cases79.K7D037P3
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

open Cases79.K7D037Root

theorem passed : Closed layout 3 := by
  apply pieces (d:=2) (n:=5) (by decide +kernel)
  intro i h
  by_cases e : i<2
  · exact ⟨0,2,by omega,by omega,_,_,Cases79.K7D037P3C0.batch⟩
  by_cases e : i<3
  · exact ⟨2,1,by omega,by omega,_,_,Cases79.K7D037P3C2.batch⟩
  by_cases e : i<5
  · exact ⟨3,2,by omega,by omega,_,_,Cases79.K7D037P3C3.batch⟩
  omega
#print axioms passed
end Cases79.K7D037P3
