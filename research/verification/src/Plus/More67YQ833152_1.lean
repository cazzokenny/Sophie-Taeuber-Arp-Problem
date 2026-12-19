import Plus.More67YP833152_1_0
import Plus.More67YP833152_1_1
import Plus.More67YP833152_1_2
import Plus.More67YP833152_1_3
import Plus.More67YP833152_1_4
namespace More67
set_option maxHeartbeats 9000000
set_option maxRecDepth 6000
def all833152_1 : List Lot := lots833152_1_0 ++ lots833152_1_1 ++ lots833152_1_2 ++ lots833152_1_3 ++ lots833152_1_4
theorem valid833152_1 : approved 416574 1 2687 2000000 all833152_1=true :=
  (approvedJoin (approvedJoin (approvedJoin (approvedJoin cert833152_1_0 cert833152_1_1) cert833152_1_2) cert833152_1_3) cert833152_1_4)
def bands833152_1 : List Band :=
  [(230, 419), (277, 411), (333, 402), (400, 394), (481, 385), (578, 377), (694, 368), (834, 360), (1002, 351), (1203, 343), (1444, 334), (1734, 326), (2082, 318), (2499, 309), (3000, 301), (3601, 292), (4322, 284), (5187, 275), (6225, 267), (7471, 259), (8966, 250), (10760, 242), (12913, 233), (15496, 225), (18596, 216), (22316, 208), (26780, 200), (32137, 191), (38565, 183), (46279, 174), (55536, 166), (66644, 158), (79974, 149), (95970, 141), (115165, 132)]
theorem computed833152_1 : passes 416574 all833152_1 192 bands833152_1=true := by decide +kernel
end More67
