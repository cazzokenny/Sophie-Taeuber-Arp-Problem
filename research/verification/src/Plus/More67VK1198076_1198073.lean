import Plus.More67Short
import Plus.More67VD060
import Plus.More67VD061
import Plus.More67VD062
namespace More67
set_option maxHeartbeats 12000000
set_option maxRecDepth 7000
theorem free1198076_1198073_2 : FreeY 1198076 1198073 2 :=
  clearY (a:=1719687285439119040) (b:=1435376517183) (by decide +kernel)
    (notNecessary (fs:=[]) (gs:=[(1198073, 1), (2113, 1), (7, 1), (3, 5), (2, 3)]) (ds:=starts1198076_1198073_2_0)
      (by decide +kernel)
      check1198076_1198073_2_0)

theorem free1198076_1198073_3 : FreeY 1198076 1198073 3 :=
  clearY (a:=686767435563824823338240) (b:=573226702854973209) (by decide +kernel)
    (notNecessary (fs:=[]) (gs:=[(1198073, 1), (1198069, 1), (2113, 1), (7, 1), (3, 4), (2, 3)]) (ds:=starts1198076_1198073_3_0)
      (by decide +kernel)
      check1198076_1198073_3_0)

theorem free1198076_1198073_4 : FreeY 1198076 1198073 4 :=
  clearY (a:=822792714456209350797551843840) (b:=686763996209349187587003) (by decide +kernel)
    (notNecessary (fs:=[(1198073, 1), (1198069, 1)]) (gs:=[(2113, 1), (587, 1), (157, 1), (13, 1), (7, 1), (3, 4), (2, 3)]) (ds:=starts1198076_1198073_4_0)
      (by decide +kernel)
      check1198076_1198073_4_0)

theorem free1198076_1198073_5 : FreeY 1198076 1198073 5 :=
  clearY (a:=2560411248447438960140047148670976) (b:=2137111447061179050458240907) (by decide +kernel)
    (notNecessary (fs:=[(1198073, 1), (1198069, 1), (2113, 1)]) (gs:=[(587, 1), (157, 1), (137, 1), (53, 1), (13, 1), (3, 5), (2, 3)]) (ds:=starts1198076_1198073_5_0)
      (by decide +kernel)
      check1198076_1198073_5_0)

theorem free1198076_1198073_6 : FreeY 1198076 1198073 6 :=
  clearY (a:=340836824570826179495922796336782983168) (b:=284488239066717484081016830640349) (by decide +kernel)
    (notNecessary (fs:=[(1198073, 1), (1198069, 1), (1198063, 1)]) (gs:=[(2113, 1), (587, 1), (157, 1), (137, 1), (53, 1), (13, 1), (3, 3), (2, 3)]) (ds:=starts1198076_1198073_6_0)
      (by decide +kernel)
      check1198076_1198073_6_0)

theorem free1198076_1198073_7 : FreeY 1198076 1198073 7 :=
  clearY (a:=408342966045324012606885265379246220814254080) (b:=340834264184510615695587105133807163289) (by decide +kernel)
    (notNecessary (fs:=[(1198073, 1), (1198069, 1), (1198063, 1), (29221, 1), (2113, 1)]) (gs:=[(587, 1), (157, 1), (137, 1), (53, 1), (41, 1), (13, 1), (3, 3), (2, 3)]) (ds:=starts1198076_1198073_7_0 ++ starts1198076_1198073_7_1 ++ starts1198076_1198073_7_2)
      (by decide +kernel)
      (ClearList.join (ClearList.join check1198076_1198073_7_0 check1198076_1198073_7_1) check1198076_1198073_7_2))

theorem eight1198076_1198073 : firstEight 1198076 1198073 :=
  assemble (by decide) (by decide)
    free1198076_1198073_2 free1198076_1198073_3 free1198076_1198073_4 free1198076_1198073_5 free1198076_1198073_6 free1198076_1198073_7
end More67
