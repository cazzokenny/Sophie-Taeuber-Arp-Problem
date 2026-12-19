import LeafCover00
import LeafCover01
import LeafCover02
import LeafCover03
import LeafCover04
import LeafCover05
import LeafCover06

open Polygon72 Rename79
namespace Leaf89
set_option maxHeartbeats 6000000
theorem full : CoveredList 7 7 disks ((candidates 7 7).filter four) := by
  apply allGroups
  intro i h
  by_cases v : i=0
  · subst i; exact checkSound batch0
  by_cases v : i=1
  · subst i; exact checkSound batch1
  by_cases v : i=2
  · subst i; exact checkSound batch2
  by_cases v : i=3
  · subst i; exact checkSound batch3
  by_cases v : i=4
  · subst i; exact checkSound batch4
  by_cases v : i=5
  · subst i; exact checkSound batch5
  by_cases v : i=6
  · subst i; exact checkSound batch6
  omega
#print axioms full
end Leaf89
