import Plus.More67YP289779_2_0
import Plus.More67YP289779_2_1
import Plus.More67YP289779_2_2
namespace More67
set_option maxHeartbeats 9000000
set_option maxRecDepth 6000
def all289779_2 : List Lot := lots289779_2_0 ++ lots289779_2_1 ++ lots289779_2_2
theorem valid289779_2 : approved 144888 2 1931 2000000 all289779_2=true :=
  (approvedJoin (approvedJoin cert289779_2_0 cert289779_2_1) cert289779_2_2)
def bands289779_2 : List Band :=
  [(230, 370), (277, 362), (333, 353), (400, 345), (481, 336), (578, 328), (694, 319), (834, 311), (1002, 303), (1203, 294), (1444, 286), (1734, 277), (2082, 269), (2499, 260), (3000, 252), (3601, 243), (4322, 235), (5187, 227), (6225, 218), (7471, 210), (8966, 201), (10760, 193), (12913, 185), (15496, 176), (18596, 168), (22316, 159), (26780, 151), (32137, 142), (38565, 134)]
theorem computed289779_2 : passes 144888 all289779_2 192 bands289779_2=true := by decide +kernel
end More67
