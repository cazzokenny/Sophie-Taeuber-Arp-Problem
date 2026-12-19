import Plus.More67Short
import Plus.More67VD025
import Plus.More67VD026
import Plus.More67VD027
namespace More67
set_option maxHeartbeats 12000000
set_option maxRecDepth 7000
theorem free716677_716675_2 : FreeY 716677 716675 2 :=
  clearY (a:=368099776140352256) (b:=513621622275) (by decide +kernel)
    (notNecessary (fs:=[]) (gs:=[(4049, 1), (263, 1), (109, 1), (59, 1), (5, 2), (3, 2), (2, 3)]) (ds:=starts716677_716675_2_0)
      (by decide +kernel)
      check716677_716675_2_0)

theorem free716677_716675_3 : FreeY 716677 716675 3 :=
  clearY (a:=17587071104433750087168) (b:=24539848110496435) (by decide +kernel)
    (notNecessary (fs:=[]) (gs:=[(716671, 1), (4049, 1), (263, 1), (109, 1), (59, 1), (5, 1), (3, 1), (2, 3)]) (ds:=starts716677_716675_3_0)
      (by decide +kernel)
      check716677_716675_3_0)

theorem free716677_716675_4 : FreeY 716677 716675 4 :=
  clearY (a:=12604091074272326807470516224) (b:=17586948405501369575015) (by decide +kernel)
    (notNecessary (fs:=[(716671, 1)]) (gs:=[(42157, 1), (4049, 1), (263, 1), (109, 1), (59, 1), (17, 1), (5, 1), (3, 1), (2, 3)]) (ds:=starts716677_716675_4_0)
      (by decide +kernel)
      check716677_716675_4_0)

theorem free716677_716675_5 : FreeY 716677 716675 5 :=
  clearY (a:=430139215896878636371555475247104) (b:=600189788234545239486536905) (by decide +kernel)
    (notNecessary (fs:=[(716671, 1), (42157, 1)]) (gs:=[(34127, 1), (4049, 1), (263, 1), (109, 1), (59, 1), (17, 1), (5, 1), (3, 1), (2, 3)]) (ds:=starts716677_716675_5_0)
      (by decide +kernel)
      check716677_716675_5_0)

theorem free716677_716675_6 : FreeY 716677 716675 6 :=
  clearY (a:=308265291021520631056584433112490541056) (b:=430135014585110364056618971021825) (by decide +kernel)
    (notNecessary (fs:=[(716671, 1), (143333, 1), (42157, 1), (34127, 1)]) (gs:=[(4049, 1), (263, 1), (109, 1), (59, 1), (17, 1), (5, 2), (3, 1), (2, 3)]) (ds:=starts716677_716675_6_0)
      (by decide +kernel)
      check716677_716675_6_0)

theorem free716677_716675_7 : FreeY 716677 716675 7 :=
  clearY (a:=220922019994065018494273913003263696134275072) (b:=308261849957608948835908721629414169975) (by decide +kernel)
    (notNecessary (fs:=[(716671, 1), (716663, 1), (143333, 1), (42157, 1), (34127, 1)]) (gs:=[(4049, 1), (263, 1), (109, 1), (59, 1), (17, 1), (5, 2), (3, 1), (2, 3)]) (ds:=starts716677_716675_7_0 ++ starts716677_716675_7_1)
      (by decide +kernel)
      (ClearList.join check716677_716675_7_0 check716677_716675_7_1))

theorem eight716677_716675 : firstEight 716677 716675 :=
  assemble (by decide) (by decide)
    free716677_716675_2 free716677_716675_3 free716677_716675_4 free716677_716675_5 free716677_716675_6 free716677_716675_7
end More67
