import Plus.More67Short
import Plus.More67VD009
import Plus.More67VD010
namespace More67
set_option maxHeartbeats 12000000
set_option maxRecDepth 7000
theorem free254744_254743_2 : FreeY 254744 254743 2 :=
  clearY (a:=16531096553267520) (b:=64893486563) (by decide +kernel)
    (notNecessary (fs:=[]) (gs:=[(254741, 1), (947, 1), (269, 1), (3, 1), (2, 3)]) (ds:=starts254744_254743_2_0)
      (by decide +kernel)
      check254744_254743_2_0)

theorem free254744_254743_3 : FreeY 254744 254743 3 :=
  clearY (a:=1403699491262087169920) (b:=5510300624524019) (by decide +kernel)
    (notNecessary (fs:=[]) (gs:=[(254741, 1), (84913, 1), (947, 1), (269, 1), (3, 1), (2, 3)]) (ds:=starts254744_254743_3_0)
      (by decide +kernel)
      check254744_254743_3_0)

theorem free254744_254743_4 : FreeY 254744 254743 4 :=
  clearY (a:=51081827658019862473820160) (b:=200525350027053575429) (by decide +kernel)
    (notNecessary (fs:=[]) (gs:=[(254741, 1), (84913, 1), (947, 1), (269, 1), (241, 1), (151, 1), (3, 1), (2, 3)]) (ds:=starts254744_254743_4_0)
      (by decide +kernel)
      check254744_254743_4_0)

theorem free254744_254743_5 : FreeY 254744 254743 5 :=
  clearY (a:=2602455657327606329481220927488) (b:=10216165007828298507381263) (by decide +kernel)
    (notNecessary (fs:=[(254741, 1)]) (gs:=[(84913, 1), (3919, 1), (947, 1), (269, 1), (241, 1), (151, 1), (13, 1), (3, 1), (2, 3)]) (ds:=starts254744_254743_5_0)
      (by decide +kernel)
      check254744_254743_5_0)

theorem free254744_254743_6 : FreeY 254744 254743 6 :=
  clearY (a:=220976244834125271840470123100291072) (b:=867464786979708654560250422593) (by decide +kernel)
    (notNecessary (fs:=[(254741, 1), (84913, 1), (3919, 1), (947, 1)]) (gs:=[(269, 1), (241, 1), (151, 1), (109, 1), (41, 1), (19, 1), (13, 1), (3, 1), (2, 3)]) (ds:=starts254744_254743_6_0)
      (by decide +kernel)
      check254744_254743_6_0)

theorem free254744_254743_7 : FreeY 254744 254743 7 :=
  clearY (a:=56289278846596730495922954457337144770560) (b:=220970172652128165284787150397537483) (by decide +kernel)
    (notNecessary (fs:=[(254741, 1), (254731, 1), (84913, 1), (3919, 1), (947, 1)]) (gs:=[(269, 1), (241, 1), (151, 1), (109, 1), (41, 1), (19, 1), (13, 1), (3, 1), (2, 3)]) (ds:=starts254744_254743_7_0 ++ starts254744_254743_7_1 ++ starts254744_254743_7_2)
      (by decide +kernel)
      (ClearList.join (ClearList.join check254744_254743_7_0 check254744_254743_7_1) check254744_254743_7_2))

theorem eight254744_254743 : firstEight 254744 254743 :=
  assemble (by decide) (by decide)
    free254744_254743_2 free254744_254743_3 free254744_254743_4 free254744_254743_5 free254744_254743_6 free254744_254743_7
end More67
