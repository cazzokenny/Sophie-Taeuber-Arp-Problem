import PartSeven00
import PartSeven01
import PartSeven02
import PartSeven03
import PartSeven04
import PartSeven05
import PartSeven06
import PartSeven07
import PartSeven08
import PartSeven09
import PartSeven10
import PartSeven11
import PartSeven12
import PartSeven13
import PartSeven14
import PartSeven15
open Sparse97 Pack104
namespace Close105.ClosedRows
set_option maxHeartbeats 100000000
set_option maxRecDepth 131072

def records : Actual := ((((PartSeven00.records ++ PartSeven01.records) ++ (PartSeven02.records ++ PartSeven03.records)) ++ ((PartSeven04.records ++ PartSeven05.records) ++ (PartSeven06.records ++ PartSeven07.records))) ++ (((PartSeven08.records ++ PartSeven09.records) ++ (PartSeven10.records ++ PartSeven11.records)) ++ ((PartSeven12.records ++ PartSeven13.records) ++ (PartSeven14.records ++ PartSeven15.records))))

def mask : Nat := 0x517e000000000000000000000000000000008a31e000000000000000060140000880001e000000000033000037300000000001000800300001200028020000001980000079000000000000000000000000000000000000000000000000383812e72a0e6401b8000000000000000080206a0016a00000e2d3e1e02c21da2f796fc00c020002003c01803ade00000000000000000000000000000000000

theorem verified : Certified records 160 mask :=
  (unite (unite (unite (unite PartSeven00.verified PartSeven01.verified (by decide +kernel)) (unite PartSeven02.verified PartSeven03.verified (by decide +kernel)) (by decide +kernel)) (unite (unite PartSeven04.verified PartSeven05.verified (by decide +kernel)) (unite PartSeven06.verified PartSeven07.verified (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (unite (unite (unite PartSeven08.verified PartSeven09.verified (by decide +kernel)) (unite PartSeven10.verified PartSeven11.verified (by decide +kernel)) (by decide +kernel)) (unite (unite PartSeven12.verified PartSeven13.verified (by decide +kernel)) (unite PartSeven14.verified PartSeven15.verified (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))

#print axioms verified
end Close105.ClosedRows
