import SignedInput00
import SignedInput01
import SignedInput02
import SignedInput03
import SignedInput04
import SignedInput05
import SignedInput06
import SignedInput07
import SignedInput08
import SignedInput09
import SignedInput10
import SignedInput11
import SignedInput12
import SignedInput13
import SignedInput14
import SignedInput15
import SignedInput16
import SignedInput17
import SignedInput18
import SignedInput19
import SignedInput20
import SignedInput21
import SignedInput22
import SignedInput23
import SignedInput24
import SignedInput25
import SignedInput26
import SignedInput27
import SignedInput28
import SignedInput29
import Endpoints
open Chart99 Case101
namespace Pack104.SignedTables
set_option maxHeartbeats 150000000
set_option maxRecDepth 131072

def additional : List Input := [SignedInput00.item, SignedInput01.item, SignedInput02.item, SignedInput03.item, SignedInput04.item, SignedInput05.item, SignedInput06.item, SignedInput07.item, SignedInput08.item, SignedInput09.item, SignedInput10.item, SignedInput11.item, SignedInput12.item, SignedInput13.item, SignedInput14.item, SignedInput15.item, SignedInput16.item, SignedInput17.item, SignedInput18.item, SignedInput19.item, SignedInput20.item, SignedInput21.item, SignedInput22.item, SignedInput23.item, SignedInput24.item, SignedInput25.item, SignedInput26.item, SignedInput27.item, SignedInput28.item, SignedInput29.item]

theorem proved : closed additional := by
  unfold additional
  apply closedCons SignedInput00.verified
  apply closedCons SignedInput01.verified
  apply closedCons SignedInput02.verified
  apply closedCons SignedInput03.verified
  apply closedCons SignedInput04.verified
  apply closedCons SignedInput05.verified
  apply closedCons SignedInput06.verified
  apply closedCons SignedInput07.verified
  apply closedCons SignedInput08.verified
  apply closedCons SignedInput09.verified
  apply closedCons SignedInput10.verified
  apply closedCons SignedInput11.verified
  apply closedCons SignedInput12.verified
  apply closedCons SignedInput13.verified
  apply closedCons SignedInput14.verified
  apply closedCons SignedInput15.verified
  apply closedCons SignedInput16.verified
  apply closedCons SignedInput17.verified
  apply closedCons SignedInput18.verified
  apply closedCons SignedInput19.verified
  apply closedCons SignedInput20.verified
  apply closedCons SignedInput21.verified
  apply closedCons SignedInput22.verified
  apply closedCons SignedInput23.verified
  apply closedCons SignedInput24.verified
  apply closedCons SignedInput25.verified
  apply closedCons SignedInput26.verified
  apply closedCons SignedInput27.verified
  apply closedCons SignedInput28.verified
  apply closedCons SignedInput29.verified
  simp [closed]

def all := additional ++ Local102.known

theorem total : all.length=65 := by decide +kernel
theorem distinct : (all.map Input.X).Nodup := by decide +kernel

theorem verified : closed all := by
  intro a h
  rcases List.mem_append.mp h with l|r
  · exact proved a l
  exact Local102.proved a r

#print axioms verified
#print axioms distinct
end Pack104.SignedTables
