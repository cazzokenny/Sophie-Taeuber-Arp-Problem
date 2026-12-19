import Strict00
import Strict01
import Strict02
import Strict03
import Strict04
import Strict05
import Strict06
import Strict07
import Strict08
import Strict09
import Strict10
import Strict11
import Strict12
import Strict13
import Strict14
import Strict15
import Strict16
import Strict17
import Strict18
import Strict19
import Strict20
import Strict21
import Strict22
import Strict23
import Strict24
import Strict25
open Chart99 Case101
namespace Batch101
set_option maxHeartbeats 100000000

def records : List Input := [Strict00.item, Strict01.item, Strict02.item, Strict03.item, Strict04.item, Strict05.item, Strict06.item, Strict07.item, Strict08.item, Strict09.item, Strict10.item, Strict11.item, Strict12.item, Strict13.item, Strict14.item, Strict15.item, Strict16.item, Strict17.item, Strict18.item, Strict19.item, Strict20.item, Strict21.item, Strict22.item, Strict23.item, Strict24.item, Strict25.item]

theorem count : records.length=26 := by decide +kernel

theorem distinct : (records.map Input.X).Nodup := by decide +kernel

theorem all : closed records := by
  unfold records
  apply closedCons Strict00.verified
  apply closedCons Strict01.verified
  apply closedCons Strict02.verified
  apply closedCons Strict03.verified
  apply closedCons Strict04.verified
  apply closedCons Strict05.verified
  apply closedCons Strict06.verified
  apply closedCons Strict07.verified
  apply closedCons Strict08.verified
  apply closedCons Strict09.verified
  apply closedCons Strict10.verified
  apply closedCons Strict11.verified
  apply closedCons Strict12.verified
  apply closedCons Strict13.verified
  apply closedCons Strict14.verified
  apply closedCons Strict15.verified
  apply closedCons Strict16.verified
  apply closedCons Strict17.verified
  apply closedCons Strict18.verified
  apply closedCons Strict19.verified
  apply closedCons Strict20.verified
  apply closedCons Strict21.verified
  apply closedCons Strict22.verified
  apply closedCons Strict23.verified
  apply closedCons Strict24.verified
  apply closedCons Strict25.verified
  simp [closed]

#print axioms all
#print axioms distinct
end Batch101
