import TreeCover00
import TreeCover01
import TreeCover02
import TreeCover03
import TreeCover04
import TreeCover05
import TreeCover06
import TreeCover07
import TreeCover08
import TreeCover09
import TreeCover10
import TreeCover11
import TreeCover12
import TreeCover13
import TreeCover14
import TreeCover15
import TreeCover16
import TreeCover17
import TreeCover18
import TreeCover19
import TreeCover20
import TreeCover21

open Polygon72 Rename79
namespace Tree88
set_option maxHeartbeats 6000000
theorem full : CoveredList 8 8 disks ((candidates 8 8).filter four) := by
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
  by_cases v : i=7
  · subst i; exact checkSound batch7
  by_cases v : i=8
  · subst i; exact checkSound batch8
  by_cases v : i=9
  · subst i; exact checkSound batch9
  by_cases v : i=10
  · subst i; exact checkSound batch10
  by_cases v : i=11
  · subst i; exact checkSound batch11
  by_cases v : i=12
  · subst i; exact checkSound batch12
  by_cases v : i=13
  · subst i; exact checkSound batch13
  by_cases v : i=14
  · subst i; exact checkSound batch14
  by_cases v : i=15
  · subst i; exact checkSound batch15
  by_cases v : i=16
  · subst i; exact checkSound batch16
  by_cases v : i=17
  · subst i; exact checkSound batch17
  by_cases v : i=18
  · subst i; exact checkSound batch18
  by_cases v : i=19
  · subst i; exact checkSound batch19
  by_cases v : i=20
  · subst i; exact checkSound batch20
  by_cases v : i=21
  · subst i; exact checkSound batch21
  omega
#print axioms full
end Tree88
