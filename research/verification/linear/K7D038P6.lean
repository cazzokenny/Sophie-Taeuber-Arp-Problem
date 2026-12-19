import K7D038P6C0
import K7D038P6C1
import K7D038P6C2
import K7D038P6C3
import K7D038P6C5
import K7D038P6C8

open Linear78 Batch79
namespace Cases79.K7D038P6
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

open Cases79.K7D038Root

theorem passed : Closed layout 6 := by
  apply pieces (d:=2) (n:=9) (by decide +kernel)
  intro i h
  by_cases e : i<1
  · exact ⟨0,1,by omega,by omega,_,_,Cases79.K7D038P6C0.batch⟩
  by_cases e : i<2
  · exact ⟨1,1,by omega,by omega,_,_,Cases79.K7D038P6C1.batch⟩
  by_cases e : i<3
  · exact ⟨2,1,by omega,by omega,_,_,Cases79.K7D038P6C2.batch⟩
  by_cases e : i<5
  · exact ⟨3,2,by omega,by omega,_,_,Cases79.K7D038P6C3.batch⟩
  by_cases e : i<8
  · exact ⟨5,3,by omega,by omega,_,_,Cases79.K7D038P6C5.batch⟩
  by_cases e : i<9
  · exact ⟨8,1,by omega,by omega,_,_,Cases79.K7D038P6C8.batch⟩
  omega
#print axioms passed
end Cases79.K7D038P6
