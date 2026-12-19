import DivideSearch
import K7D038P0
import K7D038P1
import K7D038P2
import K7D038P3
import K7D038P4
import K7D038P5
import K7D038P6

open Linear78 Batch79
namespace Cases79.K7D038
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

open Cases79.K7D038Root

theorem clear : Direct layout := by
  apply collect count
  intro i h
  by_cases e : i=0
  · subst i;exact eitherWay _ Cases79.K7D038P0.batch
  by_cases e : i=1
  · subst i;exact eitherWay _ Cases79.K7D038P1.batch
  by_cases e : i=2
  · subst i;exact eitherWay _ Cases79.K7D038P2.batch
  by_cases e : i=3
  · subst i;exact Cases79.K7D038P3.passed
  by_cases e : i=4
  · subst i;exact Cases79.K7D038P4.passed
  by_cases e : i=5
  · subst i;exact eitherWay _ Cases79.K7D038P5.batch
  by_cases e : i=6
  · subst i;exact Cases79.K7D038P6.passed
  omega
#print axioms clear
end Cases79.K7D038
