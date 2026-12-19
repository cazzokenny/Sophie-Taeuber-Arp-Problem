import Plus.More67YP1657303_1_0
import Plus.More67YP1657303_1_1
import Plus.More67YP1657303_1_2
import Plus.More67YP1657303_1_3
import Plus.More67YP1657303_1_4
import Plus.More67YP1657303_1_5
import Plus.More67YP1657303_1_6
import Plus.More67YP1657303_1_7
import Plus.More67YP1657303_1_8
import Plus.More67YP1657303_1_9
namespace More67
set_option maxHeartbeats 9000000
set_option maxRecDepth 6000
def all1657303_1 : List Lot := lots1657303_1_0 ++ lots1657303_1_1 ++ lots1657303_1_2 ++ lots1657303_1_3 ++ lots1657303_1_4 ++ lots1657303_1_5 ++ lots1657303_1_6 ++ lots1657303_1_7 ++ lots1657303_1_8 ++ lots1657303_1_9
theorem valid1657303_1 : approved 828650 1 3467 2000000 all1657303_1=true :=
  (approvedJoin (approvedJoin (approvedJoin (approvedJoin (approvedJoin (approvedJoin (approvedJoin (approvedJoin (approvedJoin cert1657303_1_0 cert1657303_1_1) cert1657303_1_2) cert1657303_1_3) cert1657303_1_4) cert1657303_1_5) cert1657303_1_6) cert1657303_1_7) cert1657303_1_8) cert1657303_1_9)
def bands1657303_1 : List Band :=
  [(230, 451), (277, 442), (333, 434), (400, 425), (481, 417), (578, 408), (694, 400), (834, 392), (1002, 383), (1203, 375), (1444, 366), (1734, 358), (2082, 349), (2499, 341), (3000, 332), (3601, 324), (4322, 316), (5187, 307), (6225, 299), (7471, 290), (8966, 282), (10760, 273), (12913, 265), (15496, 257), (18596, 248), (22316, 240), (26780, 231), (32137, 223), (38565, 215), (46279, 206), (55536, 198), (66644, 189), (79974, 181), (95970, 172), (115165, 164), (138199, 156), (165840, 147), (199009, 139), (238812, 130)]
theorem computed1657303_1 : passes 828650 all1657303_1 192 bands1657303_1=true := by decide +kernel
end More67
