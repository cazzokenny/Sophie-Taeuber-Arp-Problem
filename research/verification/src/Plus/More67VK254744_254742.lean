import Plus.More67Short
import Plus.More67VD000
import Plus.More67VD001
import Plus.More67VD002
import Plus.More67VD003
import Plus.More67VD004
import Plus.More67VD005
import Plus.More67VD006
import Plus.More67VD007
import Plus.More67VD008
import Plus.More67VD009
namespace More67
set_option maxHeartbeats 12000000
set_option maxRecDepth 7000
theorem free254744_254742_2 : FreeY 254744 254742 2 :=
  clearY (a:=688790281918319) (b:=2703874045) (by decide +kernel)
    (notNecessary (fs:=[]) (gs:=[(42457, 1), (271, 1), (47, 1), (5, 1), (3, 1), (2, 3)]) (ds:=starts254744_254742_2_0)
      (by decide +kernel)
      check254744_254742_2_0)

theorem free254744_254742_3 : FreeY 254744 254742 3 :=
  clearY (a:=175460370045026827103) (b:=688779466475210) (by decide +kernel)
    (notNecessary (fs:=[]) (gs:=[(42457, 1), (11579, 1), (271, 1), (47, 1), (11, 1), (5, 1), (3, 1), (2, 4)]) (ds:=starts254744_254742_3_0)
      (by decide +kernel)
      check254744_254742_3_0)

theorem free254744_254742_4 : FreeY 254744 254742 4 :=
  clearY (a:=8939179472683981760416541) (b:=35091385234405818912) (by decide +kernel)
    (notNecessary (fs:=[(42457, 1), (11579, 1)]) (gs:=[(271, 1), (61, 1), (47, 1), (29, 1), (11, 1), (3, 3), (2, 8)]) (ds:=starts254744_254742_4_0)
      (by decide +kernel)
      check254744_254742_4_0)

theorem free254744_254742_5 : FreeY 254744 254742 5 :=
  clearY (a:=759034668205069575258728912851) (b:=2979656308767043958243136) (by decide +kernel)
    (notNecessary (fs:=[(42457, 1), (11579, 1), (1901, 1), (271, 1)]) (gs:=[(67, 1), (61, 1), (47, 1), (29, 1), (11, 1), (3, 2), (2, 9)]) (ds:=starts254744_254742_5_0)
      (by decide +kernel)
      check254744_254742_5_0)

theorem free254744_254742_6 : FreeY 254744 254742 6 :=
  clearY (a:=193349660066545577975231274699448081) (b:=759013810844846641571190519552) (by decide +kernel)
    (notNecessary (fs:=[(42457, 1), (11579, 1), (1901, 1), (1481, 1), (271, 1), (67, 1)]) (gs:=[(61, 1), (47, 1), (43, 1), (29, 1), (11, 1), (3, 2), (2, 11)]) (ds:=starts254744_254742_6_0 ++ starts254744_254742_6_1 ++ starts254744_254742_6_2 ++ starts254744_254742_6_3)
      (by decide +kernel)
      (ClearList.join (ClearList.join (ClearList.join check254744_254742_6_0 check254744_254742_6_1) check254744_254742_6_2) check254744_254742_6_3))

theorem free254744_254742_7 : FreeY 254744 254742 7 :=
  clearY (a:=7035966508441584076007526767559387175007) (b:=27620512576643969286775623006497280) (by decide +kernel)
    (notNecessary (fs:=[(42457, 1), (11579, 1), (1901, 1), (1481, 1), (1213, 1), (271, 1), (67, 1), (61, 1), (47, 1)]) (gs:=[(43, 1), (29, 1), (11, 1), (5, 1), (3, 3), (2, 12)]) (ds:=starts254744_254742_7_0 ++ starts254744_254742_7_1 ++ starts254744_254742_7_2 ++ starts254744_254742_7_3 ++ starts254744_254742_7_4 ++ starts254744_254742_7_5 ++ starts254744_254742_7_6 ++ starts254744_254742_7_7 ++ starts254744_254742_7_8 ++ starts254744_254742_7_9 ++ starts254744_254742_7_10 ++ starts254744_254742_7_11 ++ starts254744_254742_7_12 ++ starts254744_254742_7_13 ++ starts254744_254742_7_14 ++ starts254744_254742_7_15 ++ starts254744_254742_7_16 ++ starts254744_254742_7_17 ++ starts254744_254742_7_18)
      (by decide +kernel)
      (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join check254744_254742_7_0 check254744_254742_7_1) check254744_254742_7_2) check254744_254742_7_3) check254744_254742_7_4) check254744_254742_7_5) check254744_254742_7_6) check254744_254742_7_7) check254744_254742_7_8) check254744_254742_7_9) check254744_254742_7_10) check254744_254742_7_11) check254744_254742_7_12) check254744_254742_7_13) check254744_254742_7_14) check254744_254742_7_15) check254744_254742_7_16) check254744_254742_7_17) check254744_254742_7_18))

theorem eight254744_254742 : firstEight 254744 254742 :=
  assemble (by decide) (by decide)
    free254744_254742_2 free254744_254742_3 free254744_254742_4 free254744_254742_5 free254744_254742_6 free254744_254742_7
end More67
