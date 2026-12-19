import Plus.More67Short
import Plus.More67VD023
import Plus.More67VD024
import Plus.More67VD025
namespace More67
set_option maxHeartbeats 12000000
set_option maxRecDepth 7000
theorem free716677_716674_2 : FreeY 716677 716674 2 :=
  clearY (a:=368098748894957691) (b:=513620188928) (by decide +kernel)
    (notNecessary (fs:=[]) (gs:=[(509, 1), (103, 1), (71, 1), (11, 1), (7, 2), (3, 1), (2, 11)]) (ds:=starts716677_716674_2_0)
      (by decide +kernel)
      check716677_716674_2_0)

theorem free716677_716674_3 : FreeY 716677 716674 3 :=
  clearY (a:=87934987423933477817093) (b:=122698726933009920) (by decide +kernel)
    (notNecessary (fs:=[(7963, 1), (509, 1), (103, 1)]) (gs:=[(71, 1), (11, 1), (7, 2), (5, 1), (3, 2), (2, 12)]) (ds:=starts716677_716674_3_0)
      (by decide +kernel)
      check716677_716674_3_0)

theorem free716677_716674_4 : FreeY 716677 716674 4 :=
  clearY (a:=3000957315816577797463932811) (b:=4187345296839350159360) (by decide +kernel)
    (notNecessary (fs:=[(179167, 1), (7963, 1), (509, 1)]) (gs:=[(103, 1), (71, 1), (11, 1), (7, 1), (5, 1), (3, 1), (2, 14)]) (ds:=starts716677_716674_4_0)
      (by decide +kernel)
      check716677_716674_4_0)

theorem free716677_716674_5 : FreeY 716677 716674 5 :=
  clearY (a:=430136214947937545443897881599063) (b:=600185600900933944261578752) (by decide +kernel)
    (notNecessary (fs:=[(179167, 1), (7963, 1), (6761, 1), (509, 1)]) (gs:=[(103, 1), (71, 1), (53, 1), (11, 1), (7, 1), (3, 1), (2, 15)]) (ds:=starts716677_716674_5_0)
      (by decide +kernel)
      check716677_716674_5_0)

theorem free716677_716674_6 : FreeY 716677 716674 6 :=
  clearY (a:=23712516170248751163881552886186868213) (b:=33087031806466686479252313440256) (by decide +kernel)
    (notNecessary (fs:=[(179167, 1), (7963, 1), (6761, 1), (2297, 1), (509, 1), (103, 1)]) (gs:=[(71, 1), (53, 1), (11, 1), (7, 1), (3, 2), (2, 18)]) (ds:=starts716677_716674_6_0 ++ starts716677_716674_6_1 ++ starts716677_716674_6_2 ++ starts716677_716674_6_3)
      (by decide +kernel)
      (ClearList.join (ClearList.join (ClearList.join check716677_716674_6_0 check716677_716674_6_1) check716677_716674_6_2) check716677_716674_6_3))

theorem free716677_716674_7 : FreeY 716677 716674 7 :=
  clearY (a:=514964713669292129026015684029320216981721) (b:=718552072378364498957391559233961984) (by decide +kernel)
    (notNecessary (fs:=[(358331, 1), (179167, 1), (7963, 1), (6761, 1), (2297, 1), (509, 1)]) (gs:=[(103, 1), (71, 1), (53, 1), (7, 1), (3, 1), (2, 19)]) (ds:=starts716677_716674_7_0 ++ starts716677_716674_7_1 ++ starts716677_716674_7_2)
      (by decide +kernel)
      (ClearList.join (ClearList.join check716677_716674_7_0 check716677_716674_7_1) check716677_716674_7_2))

theorem eight716677_716674 : firstEight 716677 716674 :=
  assemble (by decide) (by decide)
    free716677_716674_2 free716677_716674_3 free716677_716674_4 free716677_716674_5 free716677_716674_6 free716677_716674_7
end More67
