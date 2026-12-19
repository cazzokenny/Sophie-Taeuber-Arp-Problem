import Plus.More67Short
import Plus.More67VD064
import Plus.More67VD065
import Plus.More67VD066
import Plus.More67VD067
import Plus.More67VD068
import Plus.More67VD069
namespace More67
set_option maxHeartbeats 12000000
set_option maxRecDepth 7000
theorem free1198076_1198075_2 : FreeY 1198076 1198075 2 :=
  clearY (a:=1719693026964356928) (b:=1435381309475) (by decide +kernel)
    (notNecessary (fs:=[]) (gs:=[(1198073, 1), (2819, 1), (17, 1), (5, 2), (3, 1), (2, 3)]) (ds:=starts1198076_1198075_2_0)
      (by decide +kernel)
      check1198076_1198075_2_0)

theorem free1198076_1198075_3 : FreeY 1198076 1198075 3 :=
  clearY (a:=137354174987679140315264) (b:=114645914721601515) (by decide +kernel)
    (notNecessary (fs:=[(1198073, 1)]) (gs:=[(2819, 1), (2113, 1), (17, 1), (7, 1), (5, 1), (3, 4), (2, 3)]) (ds:=starts1198076_1198075_3_0)
      (by decide +kernel)
      check1198076_1198075_3_0)

theorem free1198076_1198075_4 : FreeY 1198076 1198075 4 :=
  clearY (a:=54853213906379590759742569984) (b:=45784572134864801824845) (by decide +kernel)
    (notNecessary (fs:=[(1198073, 1)]) (gs:=[(1198069, 1), (2819, 1), (2113, 1), (17, 1), (7, 1), (5, 1), (3, 3), (2, 3)]) (ds:=starts1198076_1198075_4_0)
      (by decide +kernel)
      check1198076_1198075_4_0)

theorem free1198076_1198075_5 : FreeY 1198076 1198075 5 :=
  clearY (a:=65717770571960570783161741850450944) (b:=54852984983901068527886574615) (by decide +kernel)
    (notNecessary (fs:=[(1198073, 1), (1198069, 1), (2819, 1), (2113, 1)]) (gs:=[(587, 1), (157, 1), (17, 1), (13, 1), (7, 1), (5, 1), (3, 3), (2, 3)]) (ds:=starts1198076_1198075_5_0 ++ starts1198076_1198075_5_1)
      (by decide +kernel)
      (ClearList.join check1198076_1198075_5_0 check1198076_1198075_5_1))

theorem free1198076_1198075_6 : FreeY 1198076 1198075 6 :=
  clearY (a:=1022520715357472328243608949198943633408) (b:=853473265645940696959252324884675) (by decide +kernel)
    (notNecessary (fs:=[(1198073, 1), (1198069, 1), (2819, 1), (2113, 1), (587, 1), (157, 1)]) (gs:=[(137, 1), (53, 1), (17, 1), (13, 1), (5, 2), (3, 4), (2, 3)]) (ds:=starts1198076_1198075_6_0 ++ starts1198076_1198075_6_1 ++ starts1198076_1198075_6_2 ++ starts1198076_1198075_6_3 ++ starts1198076_1198075_6_4 ++ starts1198076_1198075_6_5)
      (by decide +kernel)
      (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join check1198076_1198075_6_0 check1198076_1198075_6_1) check1198076_1198075_6_2) check1198076_1198075_6_3) check1198076_1198075_6_4) check1198076_1198075_6_5))

theorem free1198076_1198075_7 : FreeY 1198076 1198075 7 :=
  clearY (a:=136115912586956001391132736099464978592006144) (b:=113612749006619183246788079789812042725) (by decide +kernel)
    (notNecessary (fs:=[(1198073, 1), (1198069, 1), (1198063, 1), (2819, 1), (2113, 1), (587, 1)]) (gs:=[(157, 1), (137, 1), (53, 1), (17, 1), (13, 1), (5, 2), (3, 2), (2, 3)]) (ds:=starts1198076_1198075_7_0 ++ starts1198076_1198075_7_1 ++ starts1198076_1198075_7_2 ++ starts1198076_1198075_7_3 ++ starts1198076_1198075_7_4 ++ starts1198076_1198075_7_5 ++ starts1198076_1198075_7_6)
      (by decide +kernel)
      (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join check1198076_1198075_7_0 check1198076_1198075_7_1) check1198076_1198075_7_2) check1198076_1198075_7_3) check1198076_1198075_7_4) check1198076_1198075_7_5) check1198076_1198075_7_6))

theorem eight1198076_1198075 : firstEight 1198076 1198075 :=
  assemble (by decide) (by decide)
    free1198076_1198075_2 free1198076_1198075_3 free1198076_1198075_4 free1198076_1198075_5 free1198076_1198075_6 free1198076_1198075_7
end More67
