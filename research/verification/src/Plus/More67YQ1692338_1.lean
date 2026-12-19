import Plus.More67YP1692338_1_0
import Plus.More67YP1692338_1_1
import Plus.More67YP1692338_1_2
import Plus.More67YP1692338_1_3
import Plus.More67YP1692338_1_4
import Plus.More67YP1692338_1_5
import Plus.More67YP1692338_1_6
import Plus.More67YP1692338_1_7
import Plus.More67YP1692338_1_8
import Plus.More67YP1692338_1_9
import Plus.More67YP1692338_1_10
namespace More67
set_option maxHeartbeats 9000000
set_option maxRecDepth 6000
def all1692338_1 : List Lot := lots1692338_1_0 ++ lots1692338_1_1 ++ lots1692338_1_2 ++ lots1692338_1_3 ++ lots1692338_1_4 ++ lots1692338_1_5 ++ lots1692338_1_6 ++ lots1692338_1_7 ++ lots1692338_1_8 ++ lots1692338_1_9 ++ lots1692338_1_10
theorem valid1692338_1 : approved 846167 1 2131 2000000 all1692338_1=true :=
  (approvedJoin (approvedJoin (approvedJoin (approvedJoin (approvedJoin (approvedJoin (approvedJoin (approvedJoin (approvedJoin (approvedJoin cert1692338_1_0 cert1692338_1_1) cert1692338_1_2) cert1692338_1_3) cert1692338_1_4) cert1692338_1_5) cert1692338_1_6) cert1692338_1_7) cert1692338_1_8) cert1692338_1_9) cert1692338_1_10)
def bands1692338_1 : List Band :=
  [(230, 452), (277, 443), (333, 435), (400, 426), (481, 418), (578, 409), (694, 401), (834, 392), (1002, 384), (1203, 376), (1444, 367), (1734, 359), (2082, 350), (2499, 342), (3000, 333), (3601, 325), (4322, 317), (5187, 308), (6225, 300), (7471, 291), (8966, 283), (10760, 274), (12913, 266), (15496, 258), (18596, 249), (22316, 241), (26780, 232), (32137, 224), (38565, 215), (46279, 207), (55536, 199), (66644, 190), (79974, 182), (95970, 173), (115165, 165), (138199, 157), (165840, 148), (199009, 140), (238812, 131)]
theorem computed1692338_1 : passes 846167 all1692338_1 192 bands1692338_1=true := by decide +kernel
end More67
