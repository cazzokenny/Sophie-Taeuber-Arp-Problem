import SpanProof
import K7D700Root
import K7D701Root
import K7D702Root

open Polygon72 Search74 Rename79 Batch79 Blocks84
namespace Via7
set_option maxHeartbeats 140000000
set_option maxRecDepth 32768

def samples : List Disk := [Cases79.K7D700Root.layout, Cases79.K7D701Root.layout, Cases79.K7D702Root.layout]

def shifts : List Link := [
 (0, [0, 1, 2, 3, 4, 5, 6]),
 (1, [0, 1, 2, 3, 4, 5, 6]),
 (0, [5, 0, 1, 2, 3, 4, 6]),
 (2, [0, 1, 2, 3, 4, 5, 6]),
 (1, [5, 0, 1, 2, 3, 4, 6]),
 (0, [4, 5, 0, 1, 2, 3, 6]),
 (1, [2, 3, 4, 5, 0, 1, 6]),
 (2, [2, 3, 4, 5, 0, 1, 6]),
 (1, [4, 5, 0, 1, 2, 3, 6]),
 (0, [3, 4, 5, 0, 1, 2, 6]),
 (0, [1, 2, 3, 4, 5, 0, 6]),
 (1, [1, 2, 3, 4, 5, 0, 6]),
 (2, [1, 2, 3, 4, 5, 0, 6]),
 (1, [3, 4, 5, 0, 1, 2, 6]),
 (0, [2, 3, 4, 5, 0, 1, 6])
 ]

theorem encoded : checkList 6 7 samples (panels 6) shifts=true := by decide +kernel

theorem proof : CoveredList 6 7 samples (panels 6) := checkSound encoded
#print axioms proof
end Via7
