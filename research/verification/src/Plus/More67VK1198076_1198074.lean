import Plus.More67Short
import Plus.More67VD062
import Plus.More67VD063
import Plus.More67VD064
namespace More67
set_option maxHeartbeats 12000000
set_option maxRecDepth 7000
theorem free1198076_1198074_2 : FreeY 1198076 1198074 2 :=
  clearY (a:=143307513016711659) (b:=119614909444) (by decide +kernel)
    (notNecessary (fs:=[]) (gs:=[(199679, 1), (149759, 1), (3, 1), (2, 5)]) (ds:=starts1198076_1198074_2_0)
      (by decide +kernel)
      check1198076_1198074_2_0)

theorem free1198076_1198074_3 : FreeY 1198076 1198074 3 :=
  clearY (a:=171692288812418720586471) (b:=143307034557573080) (by decide +kernel)
    (notNecessary (fs:=[]) (gs:=[(199679, 1), (149759, 1), (5209, 1), (23, 1), (5, 1), (3, 1), (2, 6)]) (ds:=starts1198076_1198074_3_0)
      (by decide +kernel)
      check1198076_1198074_3_0)

theorem free1198076_1198074_4 : FreeY 1198076 1198074 4 :=
  clearY (a:=68566288460209353105623850519) (b:=57230524092774154936480) (by decide +kernel)
    (notNecessary (fs:=[]) (gs:=[(199679, 1), (149759, 1), (99839, 1), (5209, 1), (23, 1), (5, 1), (3, 1), (2, 8)]) (ds:=starts1198076_1198074_4_0)
      (by decide +kernel)
      check1198076_1198074_4_0)

theorem free1198076_1198074_5 : FreeY 1198076 1198074 5 :=
  clearY (a:=16429374076816143725697847694409147) (b:=13713189015546712141625769536) (by decide +kernel)
    (notNecessary (fs:=[(199679, 1), (149759, 1)]) (gs:=[(99839, 1), (13931, 1), (5209, 1), (43, 1), (23, 1), (3, 1), (2, 9)]) (ds:=starts1198076_1198074_5_0)
      (by decide +kernel)
      check1198076_1198074_5_0)

theorem free1198076_1198074_6 : FreeY 1198076 1198074 6 :=
  clearY (a:=2811917884941797085777248643186700840323) (b:=2347039726388850876463533707625472) (by decide +kernel)
    (notNecessary (fs:=[(199679, 1), (149759, 1), (99839, 1), (13931, 1)]) (gs:=[(5209, 1), (563, 1), (43, 1), (23, 1), (19, 1), (3, 1), (2, 13)]) (ds:=starts1198076_1198074_6_0 ++ starts1198076_1198074_6_1)
      (by decide +kernel)
      (ClearList.join check1198076_1198074_6_0 check1198076_1198074_6_1))

theorem free1198076_1198074_7 : FreeY 1198076 1198074 7 :=
  clearY (a:=374316572572361595375930698522766888384245967) (b:=312433234297431050973072680091687581696) (by decide +kernel)
    (notNecessary (fs:=[(199679, 1), (149759, 1), (99839, 1), (13931, 1), (5209, 1), (659, 1)]) (gs:=[(563, 1), (101, 1), (43, 1), (23, 1), (19, 1), (3, 1), (2, 14)]) (ds:=starts1198076_1198074_7_0 ++ starts1198076_1198074_7_1 ++ starts1198076_1198074_7_2 ++ starts1198076_1198074_7_3 ++ starts1198076_1198074_7_4)
      (by decide +kernel)
      (ClearList.join (ClearList.join (ClearList.join (ClearList.join check1198076_1198074_7_0 check1198076_1198074_7_1) check1198076_1198074_7_2) check1198076_1198074_7_3) check1198076_1198074_7_4))

theorem eight1198076_1198074 : firstEight 1198076 1198074 :=
  assemble (by decide) (by decide)
    free1198076_1198074_2 free1198076_1198074_3 free1198076_1198074_4 free1198076_1198074_5 free1198076_1198074_6 free1198076_1198074_7
end More67
