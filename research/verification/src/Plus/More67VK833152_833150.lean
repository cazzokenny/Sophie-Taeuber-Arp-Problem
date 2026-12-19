import Plus.More67Short
import Plus.More67VD044
import Plus.More67VD045
import Plus.More67VD046
import Plus.More67VD047
import Plus.More67VD048
import Plus.More67VD049
import Plus.More67VD050
namespace More67
set_option maxHeartbeats 12000000
set_option maxRecDepth 7000
theorem free833152_833150_2 : FreeY 833152 833150 2 :=
  clearY (a:=72290056874858032) (b:=86767157025) (by decide +kernel)
    (notNecessary (fs:=[]) (gs:=[(23143, 1), (877, 1), (19, 1), (5, 2), (3, 3), (2, 3)]) (ds:=starts833152_833150_2_0)
      (by decide +kernel)
      check833152_833150_2_0)

theorem free833152_833150_3 : FreeY 833152 833150 3 :=
  clearY (a:=2007603314500119835688) (b:=2409656993558355) (by decide +kernel)
    (notNecessary (fs:=[]) (gs:=[(416573, 1), (23143, 1), (877, 1), (19, 1), (5, 1), (3, 2), (2, 3)]) (ds:=starts833152_833150_3_0)
      (by decide +kernel)
      check833152_833150_3_0)

theorem free833152_833150_4 : FreeY 833152 833150 4 :=
  clearY (a:=209077581031571667533075923) (b:=250948908280147764765) (by decide +kernel)
    (notNecessary (fs:=[(416573, 1)]) (gs:=[(23143, 1), (8011, 1), (877, 1), (19, 1), (13, 1), (5, 1), (3, 2), (2, 3)]) (ds:=starts833152_833150_4_0)
      (by decide +kernel)
      check833152_833150_4_0)

theorem free833152_833150_5 : FreeY 833152 833150 5 :=
  clearY (a:=174191104938224650660174407564143) (b:=209076075342338869031841630) (by decide +kernel)
    (notNecessary (fs:=[(416573, 1), (23143, 1), (8011, 1), (877, 1)]) (gs:=[(727, 1), (191, 1), (19, 1), (13, 1), (5, 1), (3, 3), (2, 4)]) (ds:=starts833152_833150_5_0)
      (by decide +kernel)
      check833152_833150_5_0)

theorem free833152_833150_6 : FreeY 833152 833150 6 :=
  clearY (a:=2303577825033770590894715011802897379) (b:=2764914943027241354685532311400) (by decide +kernel)
    (notNecessary (fs:=[(416573, 1), (23143, 1), (8011, 1), (877, 1), (727, 1), (541, 1)]) (gs:=[(191, 1), (19, 1), (13, 1), (11, 1), (5, 2), (3, 1), (2, 6)]) (ds:=starts833152_833150_6_0 ++ starts833152_833150_6_1 ++ starts833152_833150_6_2)
      (by decide +kernel)
      (ClearList.join (ClearList.join check833152_833150_6_0 check833152_833150_6_1) check833152_833150_6_2))

theorem free833152_833150_7 : FreeY 833152 833150 7 :=
  clearY (a:=1919195918415160528786250180788430513647923) (b:=2303555705803829807759995018855173200) (by decide +kernel)
    (notNecessary (fs:=[(416573, 1), (23143, 1), (8011, 1), (6829, 1), (877, 1), (727, 1), (541, 1), (191, 1)]) (gs:=[(61, 1), (19, 1), (13, 1), (11, 1), (5, 2), (3, 1), (2, 7)]) (ds:=starts833152_833150_7_0 ++ starts833152_833150_7_1 ++ starts833152_833150_7_2 ++ starts833152_833150_7_3 ++ starts833152_833150_7_4 ++ starts833152_833150_7_5 ++ starts833152_833150_7_6 ++ starts833152_833150_7_7 ++ starts833152_833150_7_8 ++ starts833152_833150_7_9 ++ starts833152_833150_7_10 ++ starts833152_833150_7_11 ++ starts833152_833150_7_12 ++ starts833152_833150_7_13)
      (by decide +kernel)
      (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join check833152_833150_7_0 check833152_833150_7_1) check833152_833150_7_2) check833152_833150_7_3) check833152_833150_7_4) check833152_833150_7_5) check833152_833150_7_6) check833152_833150_7_7) check833152_833150_7_8) check833152_833150_7_9) check833152_833150_7_10) check833152_833150_7_11) check833152_833150_7_12) check833152_833150_7_13))

theorem eight833152_833150 : firstEight 833152 833150 :=
  assemble (by decide) (by decide)
    free833152_833150_2 free833152_833150_3 free833152_833150_4 free833152_833150_5 free833152_833150_6 free833152_833150_7
end More67
