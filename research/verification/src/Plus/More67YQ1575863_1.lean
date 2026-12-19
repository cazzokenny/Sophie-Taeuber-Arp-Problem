import Plus.More67YP1575863_1_0
import Plus.More67YP1575863_1_1
import Plus.More67YP1575863_1_2
import Plus.More67YP1575863_1_3
import Plus.More67YP1575863_1_4
import Plus.More67YP1575863_1_5
import Plus.More67YP1575863_1_6
import Plus.More67YP1575863_1_7
import Plus.More67YP1575863_1_8
namespace More67
set_option maxHeartbeats 9000000
set_option maxRecDepth 6000
def all1575863_1 : List Lot := lots1575863_1_0 ++ lots1575863_1_1 ++ lots1575863_1_2 ++ lots1575863_1_3 ++ lots1575863_1_4 ++ lots1575863_1_5 ++ lots1575863_1_6 ++ lots1575863_1_7 ++ lots1575863_1_8
theorem valid1575863_1 : approved 787930 1 5323 2000000 all1575863_1=true :=
  (approvedJoin (approvedJoin (approvedJoin (approvedJoin (approvedJoin (approvedJoin (approvedJoin (approvedJoin cert1575863_1_0 cert1575863_1_1) cert1575863_1_2) cert1575863_1_3) cert1575863_1_4) cert1575863_1_5) cert1575863_1_6) cert1575863_1_7) cert1575863_1_8)
def bands1575863_1 : List Band :=
  [(230, 449), (277, 440), (333, 432), (400, 423), (481, 415), (578, 406), (694, 398), (834, 389), (1002, 381), (1203, 372), (1444, 364), (1734, 355), (2082, 347), (2499, 339), (3000, 330), (3601, 322), (4322, 313), (5187, 305), (6225, 296), (7471, 288), (8966, 280), (10760, 271), (12913, 263), (15496, 254), (18596, 246), (22316, 237), (26780, 229), (32137, 221), (38565, 212), (46279, 204), (55536, 195), (66644, 187), (79974, 179), (95970, 170), (115165, 162), (138199, 153), (165840, 145), (199009, 136)]
theorem computed1575863_1 : passes 787930 all1575863_1 192 bands1575863_1=true := by decide +kernel
end More67
