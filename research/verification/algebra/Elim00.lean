import LocalTable
open Sparse97 Local102
namespace Unary103.Elim00
set_option maxHeartbeats 800000000
set_option maxRecDepth 131072

def record : Nat × Chart99.Tape := (1420,[
  5,6,0,4,8,1,0,1,2,3,4,14,0,-14,-14,0,-28,0,0,0,0,0,0,0,0,14,0,0,14,0,
  0,8,-7,0,14,14,0,14,0,0,0,0,0,-7,0,0,0,0,-14,0,-7,-14,-6,-7,0,0,0,0,14,-7,
  -14,0,0,14,7,14,0,-14,0,0,-14,0,0,-6,0,0,0,0,0,0,14,14,0,0,-28,0,0,0,-14,0,
  0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,14,14,7,14,1,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,-7,0,0,7,14,1,-1,0,-1,1,-1,2,-1,3,-1,4,-1,5,4,
  5,5,6,5,3,1,14,7])

theorem verified : good [record]=true := by decide +kernel
#print axioms verified
end Unary103.Elim00
