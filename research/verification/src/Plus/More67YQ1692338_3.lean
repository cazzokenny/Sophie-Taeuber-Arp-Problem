import Plus.More67YP1692338_3_0
import Plus.More67YP1692338_3_1
import Plus.More67YP1692338_3_2
import Plus.More67YP1692338_3_3
import Plus.More67YP1692338_3_4
import Plus.More67YP1692338_3_5
import Plus.More67YP1692338_3_6
import Plus.More67YP1692338_3_7
import Plus.More67YP1692338_3_8
import Plus.More67YP1692338_3_9
namespace More67
set_option maxHeartbeats 9000000
set_option maxRecDepth 6000
def all1692338_3 : List Lot := lots1692338_3_0 ++ lots1692338_3_1 ++ lots1692338_3_2 ++ lots1692338_3_3 ++ lots1692338_3_4 ++ lots1692338_3_5 ++ lots1692338_3_6 ++ lots1692338_3_7 ++ lots1692338_3_8 ++ lots1692338_3_9
theorem valid1692338_3 : approved 846167 3 2729 2000000 all1692338_3=true :=
  (approvedJoin (approvedJoin (approvedJoin (approvedJoin (approvedJoin (approvedJoin (approvedJoin (approvedJoin (approvedJoin cert1692338_3_0 cert1692338_3_1) cert1692338_3_2) cert1692338_3_3) cert1692338_3_4) cert1692338_3_5) cert1692338_3_6) cert1692338_3_7) cert1692338_3_8) cert1692338_3_9)
def bands1692338_3 : List Band :=
  [(230, 452), (277, 443), (333, 435), (400, 426), (481, 418), (578, 409), (694, 401), (834, 392), (1002, 384), (1203, 376), (1444, 367), (1734, 359), (2082, 350), (2499, 342), (3000, 333), (3601, 325), (4322, 317), (5187, 308), (6225, 300), (7471, 291), (8966, 283), (10760, 274), (12913, 266), (15496, 258), (18596, 249), (22316, 241), (26780, 232), (32137, 224), (38565, 215), (46279, 207), (55536, 199), (66644, 190), (79974, 182), (95970, 173), (115165, 165), (138199, 157), (165840, 148), (199009, 140), (238812, 131)]
theorem computed1692338_3 : passes 846167 all1692338_3 192 bands1692338_3=true := by decide +kernel
end More67
