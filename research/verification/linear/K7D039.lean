import Branches

open Linear78 Batch79
namespace Cases79.K7D039
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

def layout : Disk := ⟨4,7,(4,5),[4, 5, 6],[[4, 2, 5], [0, 4, 6], [0, 1, 2, 4], [5, 3, 6], [5, 2, 3], [0, 6, 3]]⟩
def tests : List Proof := [
 [(1000000,.cut 1 ⟨1,1,0,0,0,1⟩ 925820 1000000),
  (1000000000000,.inside 1 5),
  (500000,.cut 4 ⟨1,1,0,0,0,1⟩ 925820 1000000),
  (500000,.cut 6 ⟨1,1,0,0,0,1⟩ 925820 1000000),
  (500000,.cut 5 ⟨1,1,0,0,0,1⟩ 925820 1000000),
  (500000000000,.equation 0 15 false),
  (500000000000,.equation 1 7 true),
  (500000000000,.equation 3 17 false),
  (500000000000,.equation 5 6 true),
  (500000000000,.equation 8 20 false),
  (500000000000,.equation 11 16 false),
  (500000000000,.equation 12 13 false),
  (500000000000,.equation 14 21 false),
  (500000000000,.equation 18 19 false)],
 [(1000000,.cut 1 ⟨1,1,0,0,0,1⟩ 925820 1000000),
  (500000,.cut 4 ⟨1,1,0,0,0,1⟩ 925820 1000000),
  (500000,.cut 6 ⟨1,1,0,0,0,1⟩ 925820 1000000),
  (500000,.cut 5 ⟨1,1,0,0,0,1⟩ 925820 1000000),
  (1000000000000,.inside 0 1),
  (500000000000,.equation 0 15 true),
  (500000000000,.equation 1 7 false),
  (500000000000,.equation 3 17 true),
  (500000000000,.equation 5 6 false),
  (500000000000,.equation 8 20 false),
  (500000000000,.equation 11 16 true),
  (500000000000,.equation 12 13 true),
  (500000000000,.equation 14 21 false),
  (500000000000,.equation 18 19 false)],
 [(1000000,.cut 1 ⟨1,1,1,0,0,0⟩ 925820 1000000),
  (1000000000000,.inside 1 0),
  (500000,.cut 4 ⟨1,1,1,0,0,0⟩ 925820 1000000),
  (500000,.cut 6 ⟨1,1,1,0,0,0⟩ 925820 1000000),
  (500000,.cut 5 ⟨1,1,1,0,0,0⟩ 925820 1000000),
  (500000000000,.equation 0 15 false),
  (500000000000,.equation 1 7 true),
  (500000000000,.equation 3 17 false),
  (500000000000,.equation 5 6 true),
  (500000000000,.equation 8 20 true),
  (500000000000,.equation 11 16 false),
  (500000000000,.equation 12 13 false),
  (500000000000,.equation 14 21 true),
  (500000000000,.equation 18 19 true)],
 [(500000,.cut 6 ⟨1,1,1,0,0,0⟩ 925820 1000000),
  (500000,.cut 4 ⟨1,1,1,0,0,0⟩ 925820 1000000),
  (1000000,.cut 1 ⟨1,1,1,0,0,0⟩ 925820 1000000),
  (1000000000000,.inside 0 2),
  (500000,.cut 5 ⟨1,1,1,0,0,0⟩ 925820 1000000),
  (500000000000,.equation 0 15 true),
  (500000000000,.equation 1 7 false),
  (500000000000,.equation 3 17 true),
  (500000000000,.equation 5 6 false),
  (500000000000,.equation 8 20 true),
  (500000000000,.equation 11 16 true),
  (500000000000,.equation 12 13 true),
  (500000000000,.equation 14 21 true),
  (500000000000,.equation 18 19 true)]]

theorem batch : (decide ((entire layout).length=4) &&
    accepts 0 layout.r layout.k (entire layout) tests)=true := by decide +kernel
theorem clear : Direct layout := direct batch
#print axioms clear
end Cases79.K7D039
