import K7D037P1C0
import K7D037P1C1
import K7D037P1C2
import K7D037P1C3
import K7D037P1C4
import K7D037P1C7
import K7D037P1C8

open Linear78 Batch79
namespace Cases79.K7D037P1
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

open Cases79.K7D037Root

theorem passed : Closed layout 1 := by
  apply pieces (d:=2) (n:=9) (by decide +kernel)
  intro i h
  by_cases e : i<1
  · exact ⟨0,1,by omega,by omega,_,_,Cases79.K7D037P1C0.batch⟩
  by_cases e : i<2
  · exact ⟨1,1,by omega,by omega,_,_,Cases79.K7D037P1C1.batch⟩
  by_cases e : i<3
  · exact ⟨2,1,by omega,by omega,_,_,Cases79.K7D037P1C2.batch⟩
  by_cases e : i<4
  · exact ⟨3,1,by omega,by omega,_,_,Cases79.K7D037P1C3.batch⟩
  by_cases e : i<7
  · exact ⟨4,3,by omega,by omega,_,_,Cases79.K7D037P1C4.batch⟩
  by_cases e : i<8
  · exact ⟨7,1,by omega,by omega,_,_,Cases79.K7D037P1C7.batch⟩
  by_cases e : i<9
  · exact ⟨8,1,by omega,by omega,_,_,Cases79.K7D037P1C8.batch⟩
  omega
#print axioms passed
end Cases79.K7D037P1
