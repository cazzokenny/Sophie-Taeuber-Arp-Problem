import DivideSearch
import K7D037P0
import K7D037P1
import K7D037P2
import K7D037P3
import K7D037P4
import K7D037P5
import K7D037P6

open Linear78 Batch79
namespace Cases79.K7D037
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

open Cases79.K7D037Root

theorem clear : Direct layout := by
  apply collect count
  intro i h
  by_cases e : i=0
  · subst i;exact Cases79.K7D037P0.passed
  by_cases e : i=1
  · subst i;exact Cases79.K7D037P1.passed
  by_cases e : i=2
  · subst i;exact eitherWay _ Cases79.K7D037P2.batch
  by_cases e : i=3
  · subst i;exact Cases79.K7D037P3.passed
  by_cases e : i=4
  · subst i;exact eitherWay _ Cases79.K7D037P4.batch
  by_cases e : i=5
  · subst i;exact eitherWay _ Cases79.K7D037P5.batch
  by_cases e : i=6
  · subst i;exact eitherWay _ Cases79.K7D037P6.batch
  omega
#print axioms clear
end Cases79.K7D037
