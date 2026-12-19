import Plus.More67Short
import Plus.More67VD069
import Plus.More67VD070
import Plus.More67VD071
import Plus.More67VD072
import Plus.More67VD073
import Plus.More67VD074
import Plus.More67VD075
import Plus.More67VD076
namespace More67
set_option maxHeartbeats 12000000
set_option maxRecDepth 7000
theorem free1575863_1575860_2 : FreeY 1575863 1575860 2 :=
  clearY (a:=3913385399397133669) (b:=2483331587880) (by decide +kernel)
    (notNecessary (fs:=[(262643, 1)]) (gs:=[(29, 1), (19, 1), (13, 1), (11, 1), (5, 1), (3, 2), (2, 6)]) (ds:=starts1575863_1575860_2_0)
      (by decide +kernel)
      check1575863_1575860_2_0)

theorem free1575863_1575860_3 : FreeY 1575863 1575860 3 :=
  clearY (a:=411128529904464671864133) (b:=260891532183348352) (by decide +kernel)
    (notNecessary (fs:=[(262643, 1)]) (gs:=[(98491, 1), (29, 1), (19, 1), (13, 1), (11, 1), (3, 1), (2, 10)]) (ds:=starts1575863_1575860_3_0)
      (by decide +kernel)
      check1575863_1575860_3_0)

theorem free1575863_1575860_4 : FreeY 1575863 1575860 4 :=
  clearY (a:=647878127235540366551109580449) (b:=411126964557258233892608) (by decide +kernel)
    (notNecessary (fs:=[(262643, 1), (98491, 1), (3631, 1), (31, 1)]) (gs:=[(29, 1), (19, 1), (13, 1), (11, 1), (7, 1), (3, 1), (2, 11)]) (ds:=starts1575863_1575860_4_0)
      (by decide +kernel)
      check1575863_1575860_4_0)

theorem free1575863_1575860_5 : FreeY 1575863 1575860 5 :=
  clearY (a:=340319798227417840723310861153379033) (b:=215958416450494834132044700672) (by decide +kernel)
    (notNecessary (fs:=[(262643, 1), (131321, 1), (98491, 1), (3631, 1), (31, 1)]) (gs:=[(29, 1), (19, 1), (13, 1), (11, 1), (7, 1), (3, 1), (2, 13)]) (ds:=starts1575863_1575860_5_0 ++ starts1575863_1575860_5_1 ++ starts1575863_1575860_5_2)
      (by decide +kernel)
      (ClearList.join (ClearList.join check1575863_1575860_5_0 check1575863_1575860_5_1) check1575863_1575860_5_2))

theorem free1575863_1575860_6 : FreeY 1575863 1575860 6 :=
  clearY (a:=48753873974261652444180790657971926888547) (b:=30938006414864753124271149232179200) (by decide +kernel)
    (notNecessary (fs:=[(262643, 1), (131321, 1), (98491, 1), (31517, 1), (3631, 1), (31, 1), (29, 1)]) (gs:=[(19, 1), (13, 1), (7, 1), (5, 2), (3, 1), (2, 14)]) (ds:=starts1575863_1575860_6_0 ++ starts1575863_1575860_6_1 ++ starts1575863_1575860_6_2 ++ starts1575863_1575860_6_3 ++ starts1575863_1575860_6_4 ++ starts1575863_1575860_6_5 ++ starts1575863_1575860_6_6 ++ starts1575863_1575860_6_7 ++ starts1575863_1575860_6_8)
      (by decide +kernel)
      (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join check1575863_1575860_6_0 check1575863_1575860_6_1) check1575863_1575860_6_2) check1575863_1575860_6_3) check1575863_1575860_6_4) check1575863_1575860_6_5) check1575863_1575860_6_6) check1575863_1575860_6_7) check1575863_1575860_6_8))

theorem free1575863_1575860_7 : FreeY 1575863 1575860 7 :=
  clearY (a:=844270835612289035375878751824099857928968399) (b:=535753797064305400894246615112429977600) (by decide +kernel)
    (notNecessary (fs:=[(262643, 1), (131321, 1), (98491, 1), (31517, 1), (3631, 1), (701, 1), (281, 1)]) (gs:=[(31, 1), (29, 1), (19, 1), (5, 2), (3, 1), (2, 17)]) (ds:=starts1575863_1575860_7_0 ++ starts1575863_1575860_7_1 ++ starts1575863_1575860_7_2 ++ starts1575863_1575860_7_3 ++ starts1575863_1575860_7_4 ++ starts1575863_1575860_7_5 ++ starts1575863_1575860_7_6 ++ starts1575863_1575860_7_7 ++ starts1575863_1575860_7_8)
      (by decide +kernel)
      (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join check1575863_1575860_7_0 check1575863_1575860_7_1) check1575863_1575860_7_2) check1575863_1575860_7_3) check1575863_1575860_7_4) check1575863_1575860_7_5) check1575863_1575860_7_6) check1575863_1575860_7_7) check1575863_1575860_7_8))

theorem eight1575863_1575860 : firstEight 1575863 1575860 :=
  assemble (by decide) (by decide)
    free1575863_1575860_2 free1575863_1575860_3 free1575863_1575860_4 free1575863_1575860_5 free1575863_1575860_6 free1575863_1575860_7
end More67
