import Plus.More67YP833152_2_0
import Plus.More67YP833152_2_1
import Plus.More67YP833152_2_2
import Plus.More67YP833152_2_3
import Plus.More67YP833152_2_4
import Plus.More67YP833152_2_5
namespace More67
set_option maxHeartbeats 9000000
set_option maxRecDepth 6000
def all833152_2 : List Lot := lots833152_2_0 ++ lots833152_2_1 ++ lots833152_2_2 ++ lots833152_2_3 ++ lots833152_2_4 ++ lots833152_2_5
theorem valid833152_2 : approved 416574 2 3331 2000000 all833152_2=true :=
  (approvedJoin (approvedJoin (approvedJoin (approvedJoin (approvedJoin cert833152_2_0 cert833152_2_1) cert833152_2_2) cert833152_2_3) cert833152_2_4) cert833152_2_5)
def bands833152_2 : List Band :=
  [(230, 419), (277, 411), (333, 402), (400, 394), (481, 385), (578, 377), (694, 368), (834, 360), (1002, 351), (1203, 343), (1444, 334), (1734, 326), (2082, 318), (2499, 309), (3000, 301), (3601, 292), (4322, 284), (5187, 275), (6225, 267), (7471, 259), (8966, 250), (10760, 242), (12913, 233), (15496, 225), (18596, 216), (22316, 208), (26780, 200), (32137, 191), (38565, 183), (46279, 174), (55536, 166), (66644, 158), (79974, 149), (95970, 141), (115165, 132)]
theorem computed833152_2 : passes 416574 all833152_2 192 bands833152_2=true := by decide +kernel
end More67
