import Plus.More67YP1198076_2_0
import Plus.More67YP1198076_2_1
import Plus.More67YP1198076_2_2
import Plus.More67YP1198076_2_3
import Plus.More67YP1198076_2_4
import Plus.More67YP1198076_2_5
import Plus.More67YP1198076_2_6
namespace More67
set_option maxHeartbeats 9000000
set_option maxRecDepth 6000
def all1198076_2 : List Lot := lots1198076_2_0 ++ lots1198076_2_1 ++ lots1198076_2_2 ++ lots1198076_2_3 ++ lots1198076_2_4 ++ lots1198076_2_5 ++ lots1198076_2_6
theorem valid1198076_2 : approved 599036 2 1163 2000000 all1198076_2=true :=
  (approvedJoin (approvedJoin (approvedJoin (approvedJoin (approvedJoin (approvedJoin cert1198076_2_0 cert1198076_2_1) cert1198076_2_2) cert1198076_2_3) cert1198076_2_4) cert1198076_2_5) cert1198076_2_6)
def bands1198076_2 : List Band :=
  [(230, 436), (277, 427), (333, 419), (400, 410), (481, 402), (578, 393), (694, 385), (834, 377), (1002, 368), (1203, 360), (1444, 351), (1734, 343), (2082, 334), (2499, 326), (3000, 317), (3601, 309), (4322, 301), (5187, 292), (6225, 284), (7471, 275), (8966, 267), (10760, 258), (12913, 250), (15496, 242), (18596, 233), (22316, 225), (26780, 216), (32137, 208), (38565, 200), (46279, 191), (55536, 183), (66644, 174), (79974, 166), (95970, 157), (115165, 149), (138199, 141), (165840, 132)]
theorem computed1198076_2 : passes 599036 all1198076_2 192 bands1198076_2=true := by decide +kernel
end More67
