import K8D701Root

open Linear78 Batch79
namespace Cases79.K8D701P1
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

open Cases79.K8D701Root
def tests : List Proof := [
 [(9000661,.cut 6 ⟨-7320500,2679500,10000000,10000000,8125000,804500⟩ 6167754570141 1000000),
  (2752359050589,.cut 1 ⟨1,1,1,0,0,0⟩ 866025 1000000),
  (97247640949411,.cut 7 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (2935850,.cut 0 ⟨-2722750,-8125000,1875000,10000000,10000000,7277250⟩ 4524076217859 1000000),
  (100000000000000,.cut 3 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (2752359050589000000,.equation 0 5 false),
  (100000000000000000000,.equation 2 10 false),
  (73130367486322000000,.equation 3 9 true),
  (2313589000000,.equation 6 14 true)]]

theorem batch : checked layout 1 1 tests=true := by decide +kernel
#print axioms batch
end Cases79.K8D701P1
