import Plus.More67Short
import Plus.More67VD027
import Plus.More67VD028
import Plus.More67VD029
import Plus.More67VD030
import Plus.More67VD031
import Plus.More67VD032
namespace More67
set_option maxHeartbeats 12000000
set_option maxRecDepth 7000
theorem free716677_716676_2 : FreeY 716677 716676 2 :=
  clearY (a:=122700267795726725) (b:=171207685208) (by decide +kernel)
    (notNecessary (fs:=[]) (gs:=[(59723, 1), (103, 1), (71, 1), (7, 2), (3, 1), (2, 6)]) (ds:=starts716677_716676_2_0)
      (by decide +kernel)
      check716677_716676_2_0)

theorem free716677_716676_3 : FreeY 716677 716676 3 :=
  clearY (a:=87935723621431267732475) (b:=122699754173387776) (by decide +kernel)
    (notNecessary (fs:=[(59723, 1), (509, 1)]) (gs:=[(103, 1), (71, 1), (11, 1), (7, 2), (3, 1), (2, 13)]) (ds:=starts716677_716676_3_0)
      (by decide +kernel)
      check716677_716676_3_0)

theorem free716677_716676_4 : FreeY 716677 716676 4 :=
  clearY (a:=12604161422409505042913025155) (b:=17587046564688363485184) (by decide +kernel)
    (notNecessary (fs:=[(59723, 1), (7963, 1), (509, 1), (103, 1)]) (gs:=[(71, 1), (11, 1), (7, 2), (3, 3), (2, 14)]) (ds:=starts716677_716676_4_0)
      (by decide +kernel)
      check716677_716676_4_0)

theorem free716677_716676_5 : FreeY 716677 716676 5 :=
  clearY (a:=430142216862569178599492809464685) (b:=600193975591527622961897472) (by decide +kernel)
    (notNecessary (fs:=[(179167, 1), (59723, 1), (7963, 1), (509, 1)]) (gs:=[(103, 1), (71, 1), (11, 1), (7, 1), (3, 2), (2, 16)]) (ds:=starts716677_716676_5_0)
      (by decide +kernel)
      check716677_716676_5_0)

theorem free716677_716676_6 : FreeY 716677 716676 6 :=
  clearY (a:=308267871847813140381005514295008475525) (b:=430138615711277735437611213668352) (by decide +kernel)
    (notNecessary (fs:=[(179167, 1), (59723, 1), (7963, 1), (6761, 1), (509, 1), (103, 1)]) (gs:=[(71, 1), (53, 1), (11, 1), (7, 1), (3, 2), (2, 17)]) (ds:=starts716677_716676_6_0 ++ starts716677_716676_6_1 ++ starts716677_716676_6_2 ++ starts716677_716676_6_3)
      (by decide +kernel)
      (ClearList.join (ClearList.join (ClearList.join check716677_716676_6_0 check716677_716676_6_1) check716677_716676_6_2) check716677_716676_6_3))

theorem free716677_716676_7 : FreeY 716677 716676 7 :=
  clearY (a:=16994167526313023740374811914707973776551775) (b:=23712681606931318999204630987108909056) (by decide +kernel)
    (notNecessary (fs:=[(179167, 1), (59723, 1), (7963, 1), (6761, 1), (2297, 1), (509, 1), (103, 1), (71, 1)]) (gs:=[(53, 1), (11, 1), (7, 1), (3, 3), (2, 20)]) (ds:=starts716677_716676_7_0 ++ starts716677_716676_7_1 ++ starts716677_716676_7_2 ++ starts716677_716676_7_3 ++ starts716677_716676_7_4 ++ starts716677_716676_7_5 ++ starts716677_716676_7_6 ++ starts716677_716676_7_7 ++ starts716677_716676_7_8 ++ starts716677_716676_7_9 ++ starts716677_716676_7_10)
      (by decide +kernel)
      (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join check716677_716676_7_0 check716677_716676_7_1) check716677_716676_7_2) check716677_716676_7_3) check716677_716676_7_4) check716677_716676_7_5) check716677_716676_7_6) check716677_716676_7_7) check716677_716676_7_8) check716677_716676_7_9) check716677_716676_7_10))

theorem eight716677_716676 : firstEight 716677 716676 :=
  assemble (by decide) (by decide)
    free716677_716676_2 free716677_716676_3 free716677_716676_4 free716677_716676_5 free716677_716676_6 free716677_716676_7
end More67
