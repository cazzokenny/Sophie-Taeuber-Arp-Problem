import Branches

open Linear78 Batch79
namespace Section107.Rim8Disk203
set_option maxRecDepth 32768
set_option maxHeartbeats 1550000000

def layout : Disk := ⟨4,8,(5,6),[5, 6, 7],[[5, 4, 6], [0, 5, 7], [0, 4, 5], [6, 3, 7], [4, 3, 6], [0, 7, 3], [0, 1, 2, 4], [4, 2, 3]]⟩
def tests : List Proof := [
 [(1000000,.cut 1 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (62500000000,.width 4 1),
  (500000,.cut 5 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (1000000000000,.inside 0 5),
  (500000,.cut 6 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (500000,.cut 7 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (1000000000000,.equation 2 10 true),
  (1000000000000,.equation 6 16 false),
  (500000000000,.equation 7 21 false),
  (500000000000,.equation 8 14 true),
  (500000000000,.equation 11 13 true),
  (500000000000,.equation 12 23 false),
  (500000000000,.equation 15 26 false),
  (500000000000,.equation 17 22 false),
  (500000000000,.equation 18 19 false),
  (500000000000,.equation 20 27 false),
  (500000000000,.equation 24 25 false)],
 [(1000000,.cut 1 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (62500000000,.width 4 1),
  (1000000000000,.inside 2 1),
  (500000,.cut 5 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (500000,.cut 6 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (500000,.cut 7 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (1000000000000,.equation 0 5 true),
  (500000000000,.equation 7 21 true),
  (500000000000,.equation 8 14 false),
  (500000000000,.equation 11 13 false),
  (500000000000,.equation 12 23 false),
  (500000000000,.equation 15 26 false),
  (500000000000,.equation 17 22 false),
  (500000000000,.equation 18 19 true),
  (500000000000,.equation 20 27 false),
  (500000000000,.equation 24 25 false)],
 [(1000000,.cut 1 ⟨1,1,1,0,0,0⟩ 866025 1000000),
  (500000,.cut 6 ⟨1,1,1,0,0,0⟩ 866025 1000000),
  (500000,.cut 7 ⟨1,1,1,0,0,0⟩ 866025 1000000),
  (1000000000000,.inside 0 0),
  (500000,.cut 5 ⟨1,1,1,0,0,0⟩ 866025 1000000),
  (62500000000,.width 4 2),
  (1000000000000,.equation 2 10 true),
  (1000000000000,.equation 6 16 false),
  (500000000000,.equation 7 21 false),
  (500000000000,.equation 8 14 true),
  (500000000000,.equation 11 13 true),
  (500000000000,.equation 12 23 false),
  (500000000000,.equation 15 26 true),
  (500000000000,.equation 17 22 false),
  (500000000000,.equation 18 19 false),
  (500000000000,.equation 20 27 true),
  (500000000000,.equation 24 25 true)],
 [(500000,.cut 7 ⟨1,1,1,0,0,0⟩ 866025 1000000),
  (1000000,.cut 1 ⟨1,1,1,0,0,0⟩ 866025 1000000),
  (500000,.cut 6 ⟨1,1,1,0,0,0⟩ 866025 1000000),
  (62500000000,.width 4 2),
  (500000,.cut 5 ⟨1,1,1,0,0,0⟩ 866025 1000000),
  (1000000000000,.inside 2 2),
  (1000000000000,.equation 0 5 true),
  (500000000000,.equation 7 21 true),
  (500000000000,.equation 8 14 false),
  (500000000000,.equation 11 13 false),
  (500000000000,.equation 12 23 false),
  (500000000000,.equation 15 26 true),
  (500000000000,.equation 17 22 false),
  (500000000000,.equation 18 19 true),
  (500000000000,.equation 20 27 true),
  (500000000000,.equation 24 25 true)]]

theorem batch : (decide ((entire layout).length=4) &&
    accepts 0 layout.r layout.k (entire layout) tests)=true := by decide +kernel
theorem clear : Direct layout := direct batch
#print axioms clear
end Section107.Rim8Disk203
