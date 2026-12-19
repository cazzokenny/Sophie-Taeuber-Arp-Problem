import Plus.More67YP254744_2_0
import Plus.More67YP254744_2_1
namespace More67
set_option maxHeartbeats 9000000
set_option maxRecDepth 6000
def all254744_2 : List Lot := lots254744_2_0 ++ lots254744_2_1
theorem valid254744_2 : approved 127370 2 2273 2000000 all254744_2=true :=
  (approvedJoin cert254744_2_0 cert254744_2_1)
def bands254744_2 : List Band :=
  [(230, 364), (277, 356), (333, 347), (400, 339), (481, 330), (578, 322), (694, 314), (834, 305), (1002, 297), (1203, 288), (1444, 280), (1734, 271), (2082, 263), (2499, 254), (3000, 246), (3601, 238), (4322, 229), (5187, 221), (6225, 212), (7471, 204), (8966, 195), (10760, 187), (12913, 179), (15496, 170), (18596, 162), (22316, 153), (26780, 145), (32137, 136)]
theorem computed254744_2 : passes 127370 all254744_2 192 bands254744_2=true := by decide +kernel
end More67
