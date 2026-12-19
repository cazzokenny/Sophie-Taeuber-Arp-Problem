import LedgerB00
import LedgerB01
import LedgerB02
import LedgerB03
import LedgerB04
import LedgerB05
import LedgerB06
import LedgerB07
import LedgerB08
import LedgerB09
import LedgerB10
import LedgerB11
import LedgerB12
import LedgerB13
import LedgerB14
import LedgerB15
namespace Pack104.FiveSeven
set_option maxHeartbeats 550000000
set_option maxRecDepth 131072

def records : Actual := ((((LedgerB00.records ++ LedgerB01.records) ++ (LedgerB02.records ++ LedgerB03.records)) ++ ((LedgerB04.records ++ LedgerB05.records) ++ (LedgerB06.records ++ LedgerB07.records))) ++ (((LedgerB08.records ++ LedgerB09.records) ++ (LedgerB10.records ++ LedgerB11.records)) ++ ((LedgerB12.records ++ LedgerB13.records) ++ (LedgerB14.records ++ LedgerB15.records))))

def mask : Nat := 0x1c0ffcf3fc00003cb39dd360100008d00005fbe7eff7feffffc2efe0000029e5c002a6f8978dfbd0078350004075148e0ef984b7fbd7fef010e0860256107e81d0f7e1ffff8cc03fc8c0ff5fb9fd3ee256ffcfffd6c742507de1deffc67fe00e86434eb9f8fc1fffffeffffffff83e17fffffe42fff000000004432018800109f007ffe70feed88679f8140f1500e140fff8012c001f109c040080101ff3fdffe8ff83fe7fc52000000000000000000000000000000000000

theorem verified : Certified records 691 mask :=
  (unite (unite (unite (unite LedgerB00.verified LedgerB01.verified (by decide +kernel)) (unite LedgerB02.verified LedgerB03.verified (by decide +kernel)) (by decide +kernel)) (unite (unite LedgerB04.verified LedgerB05.verified (by decide +kernel)) (unite LedgerB06.verified LedgerB07.verified (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (unite (unite (unite LedgerB08.verified LedgerB09.verified (by decide +kernel)) (unite LedgerB10.verified LedgerB11.verified (by decide +kernel)) (by decide +kernel)) (unite (unite LedgerB12.verified LedgerB13.verified (by decide +kernel)) (unite LedgerB14.verified LedgerB15.verified (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))

theorem size : records.length=691 := lengthOf verified

theorem distinct : (ids records).Nodup := disjointIds verified

#print axioms verified
#print axioms distinct
end Pack104.FiveSeven
