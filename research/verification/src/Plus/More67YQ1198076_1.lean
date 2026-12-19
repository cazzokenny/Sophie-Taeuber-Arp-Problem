import Plus.More67YP1198076_1_0
import Plus.More67YP1198076_1_1
import Plus.More67YP1198076_1_2
import Plus.More67YP1198076_1_3
import Plus.More67YP1198076_1_4
import Plus.More67YP1198076_1_5
namespace More67
set_option maxHeartbeats 9000000
set_option maxRecDepth 6000
def all1198076_1 : List Lot := lots1198076_1_0 ++ lots1198076_1_1 ++ lots1198076_1_2 ++ lots1198076_1_3 ++ lots1198076_1_4 ++ lots1198076_1_5
theorem valid1198076_1 : approved 599036 1 2549 2000000 all1198076_1=true :=
  (approvedJoin (approvedJoin (approvedJoin (approvedJoin (approvedJoin cert1198076_1_0 cert1198076_1_1) cert1198076_1_2) cert1198076_1_3) cert1198076_1_4) cert1198076_1_5)
def bands1198076_1 : List Band :=
  [(230, 436), (277, 427), (333, 419), (400, 410), (481, 402), (578, 393), (694, 385), (834, 377), (1002, 368), (1203, 360), (1444, 351), (1734, 343), (2082, 334), (2499, 326), (3000, 317), (3601, 309), (4322, 301), (5187, 292), (6225, 284), (7471, 275), (8966, 267), (10760, 258), (12913, 250), (15496, 242), (18596, 233), (22316, 225), (26780, 216), (32137, 208), (38565, 200), (46279, 191), (55536, 183), (66644, 174), (79974, 166), (95970, 157), (115165, 149), (138199, 141), (165840, 132)]
theorem computed1198076_1 : passes 599036 all1198076_1 192 bands1198076_1=true := by decide +kernel
end More67
