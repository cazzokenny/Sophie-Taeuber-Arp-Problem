import SpanProof
import K8D700Root
import K8D701Root
import K8D702Root
import K8D703Root

open Polygon72 Search74 Rename79 Batch79 Blocks84
namespace Via8
set_option maxHeartbeats 140000000
set_option maxRecDepth 32768

def samples : List Disk := [Cases79.K8D700Root.layout, Cases79.K8D701Root.layout, Cases79.K8D702Root.layout, Cases79.K8D703Root.layout]

def shifts : List Link := [
 (0, [0, 1, 2, 3, 4, 5, 6, 7]),
 (1, [0, 1, 2, 3, 4, 5, 6, 7]),
 (2, [0, 1, 2, 3, 4, 5, 6, 7]),
 (3, [0, 1, 2, 3, 4, 5, 6, 7]),
 (0, [6, 0, 1, 2, 3, 4, 5, 7]),
 (2, [4, 5, 6, 0, 1, 2, 3, 7]),
 (1, [6, 0, 1, 2, 3, 4, 5, 7]),
 (1, [2, 3, 4, 5, 6, 0, 1, 7]),
 (3, [2, 3, 4, 5, 6, 0, 1, 7]),
 (2, [6, 0, 1, 2, 3, 4, 5, 7]),
 (3, [4, 5, 6, 0, 1, 2, 3, 7]),
 (3, [6, 0, 1, 2, 3, 4, 5, 7]),
 (0, [5, 6, 0, 1, 2, 3, 4, 7]),
 (0, [3, 4, 5, 6, 0, 1, 2, 7]),
 (2, [3, 4, 5, 6, 0, 1, 2, 7]),
 (1, [5, 6, 0, 1, 2, 3, 4, 7]),
 (0, [1, 2, 3, 4, 5, 6, 0, 7]),
 (2, [1, 2, 3, 4, 5, 6, 0, 7]),
 (1, [3, 4, 5, 6, 0, 1, 2, 7]),
 (1, [1, 2, 3, 4, 5, 6, 0, 7]),
 (3, [1, 2, 3, 4, 5, 6, 0, 7]),
 (2, [5, 6, 0, 1, 2, 3, 4, 7]),
 (3, [3, 4, 5, 6, 0, 1, 2, 7]),
 (3, [5, 6, 0, 1, 2, 3, 4, 7]),
 (0, [4, 5, 6, 0, 1, 2, 3, 7]),
 (0, [2, 3, 4, 5, 6, 0, 1, 7]),
 (2, [2, 3, 4, 5, 6, 0, 1, 7]),
 (1, [4, 5, 6, 0, 1, 2, 3, 7])
 ]

theorem encoded : checkList 7 8 samples (panels 7) shifts=true := by decide +kernel

theorem proof : CoveredList 7 8 samples (panels 7) := checkSound encoded
#print axioms proof
end Via8
