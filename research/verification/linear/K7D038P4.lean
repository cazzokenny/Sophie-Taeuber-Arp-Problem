import K7D038P4C0
import K7D038P4C1
import K7D038P4C2
import K7D038P4C3
import K7D038P4C4

open Linear78 Batch79
namespace Cases79.K7D038P4
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

open Cases79.K7D038Root

theorem passed : Closed layout 4 := by
  apply pieces (d:=2) (n:=5) (by decide +kernel)
  intro i h
  by_cases e : i<1
  · exact ⟨0,1,by omega,by omega,_,_,Cases79.K7D038P4C0.batch⟩
  by_cases e : i<2
  · exact ⟨1,1,by omega,by omega,_,_,Cases79.K7D038P4C1.batch⟩
  by_cases e : i<3
  · exact ⟨2,1,by omega,by omega,_,_,Cases79.K7D038P4C2.batch⟩
  by_cases e : i<4
  · exact ⟨3,1,by omega,by omega,_,_,Cases79.K7D038P4C3.batch⟩
  by_cases e : i<5
  · exact ⟨4,1,by omega,by omega,_,_,Cases79.K7D038P4C4.batch⟩
  omega
#print axioms passed
end Cases79.K7D038P4
