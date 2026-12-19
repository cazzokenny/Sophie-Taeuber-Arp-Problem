import K7D038P3C0
import K7D038P3C5
import K7D038P3C9
import K7D038P3C10
import K7D038P3C11
import K7D038P3C12
import K7D038P3C13
import K7D038P3C14
import K7D038P3C15
import K7D038P3C16
import K7D038P3C19

open Linear78 Batch79
namespace Cases79.K7D038P3
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

open Cases79.K7D038Root

theorem passed : Closed layout 3 := by
  apply pieces (d:=3) (n:=20) (by decide +kernel)
  intro i h
  by_cases e : i<5
  · exact ⟨0,5,by omega,by omega,_,_,Cases79.K7D038P3C0.batch⟩
  by_cases e : i<9
  · exact ⟨5,4,by omega,by omega,_,_,Cases79.K7D038P3C5.batch⟩
  by_cases e : i<10
  · exact ⟨9,1,by omega,by omega,_,_,Cases79.K7D038P3C9.batch⟩
  by_cases e : i<11
  · exact ⟨10,1,by omega,by omega,_,_,Cases79.K7D038P3C10.batch⟩
  by_cases e : i<12
  · exact ⟨11,1,by omega,by omega,_,_,Cases79.K7D038P3C11.batch⟩
  by_cases e : i<13
  · exact ⟨12,1,by omega,by omega,_,_,Cases79.K7D038P3C12.batch⟩
  by_cases e : i<14
  · exact ⟨13,1,by omega,by omega,_,_,Cases79.K7D038P3C13.batch⟩
  by_cases e : i<15
  · exact ⟨14,1,by omega,by omega,_,_,Cases79.K7D038P3C14.batch⟩
  by_cases e : i<16
  · exact ⟨15,1,by omega,by omega,_,_,Cases79.K7D038P3C15.batch⟩
  by_cases e : i<19
  · exact ⟨16,3,by omega,by omega,_,_,Cases79.K7D038P3C16.batch⟩
  by_cases e : i<20
  · exact ⟨19,1,by omega,by omega,_,_,Cases79.K7D038P3C19.batch⟩
  omega
#print axioms passed
end Cases79.K7D038P3
