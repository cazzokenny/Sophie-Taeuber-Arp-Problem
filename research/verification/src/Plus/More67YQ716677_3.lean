import Plus.More67YP716677_3_0
import Plus.More67YP716677_3_1
import Plus.More67YP716677_3_2
import Plus.More67YP716677_3_3
namespace More67
set_option maxHeartbeats 9000000
set_option maxRecDepth 6000
def all716677_3 : List Lot := lots716677_3_0 ++ lots716677_3_1 ++ lots716677_3_2 ++ lots716677_3_3
theorem valid716677_3 : approved 358337 3 2297 2000000 all716677_3=true :=
  (approvedJoin (approvedJoin (approvedJoin cert716677_3_0 cert716677_3_1) cert716677_3_2) cert716677_3_3)
def bands716677_3 : List Band :=
  [(230, 412), (277, 404), (333, 395), (400, 387), (481, 378), (578, 370), (694, 361), (834, 353), (1002, 344), (1203, 336), (1444, 327), (1734, 319), (2082, 311), (2499, 302), (3000, 294), (3601, 285), (4322, 277), (5187, 268), (6225, 260), (7471, 252), (8966, 243), (10760, 235), (12913, 226), (15496, 218), (18596, 210), (22316, 201), (26780, 193), (32137, 184), (38565, 176), (46279, 167), (55536, 159), (66644, 151), (79974, 142), (95970, 134)]
theorem computed716677_3 : passes 358337 all716677_3 192 bands716677_3=true := by decide +kernel
end More67
