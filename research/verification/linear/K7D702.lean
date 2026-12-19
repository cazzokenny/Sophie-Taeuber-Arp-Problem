import K7D702P0
import K7D702P1
import K7D702P2
import K7D702P3
import K7D702P4
import K7D702P5
import K7D702P6
import K7D702P7
import K7D702P8

open Linear78 Batch79
namespace Cases79.K7D702
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

open Cases79.K7D702Root

theorem clear : Direct layout := by
  apply assemble count
  intro i h
  by_cases e : i=0
  · subst i;exact ⟨_,_,Cases79.K7D702P0.batch⟩
  by_cases e : i=1
  · subst i;exact ⟨_,_,Cases79.K7D702P1.batch⟩
  by_cases e : i=2
  · subst i;exact ⟨_,_,Cases79.K7D702P2.batch⟩
  by_cases e : i=3
  · subst i;exact ⟨_,_,Cases79.K7D702P3.batch⟩
  by_cases e : i=4
  · subst i;exact ⟨_,_,Cases79.K7D702P4.batch⟩
  by_cases e : i=5
  · subst i;exact ⟨_,_,Cases79.K7D702P5.batch⟩
  by_cases e : i=6
  · subst i;exact ⟨_,_,Cases79.K7D702P6.batch⟩
  by_cases e : i=7
  · subst i;exact ⟨_,_,Cases79.K7D702P7.batch⟩
  by_cases e : i=8
  · subst i;exact ⟨_,_,Cases79.K7D702P8.batch⟩
  omega
#print axioms clear
end Cases79.K7D702
