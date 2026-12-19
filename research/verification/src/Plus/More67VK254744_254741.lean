import Plus.More67Short
import Plus.More67VD000
namespace More67
set_option maxHeartbeats 12000000
set_option maxRecDepth 7000
theorem free254744_254741_2 : FreeY 254744 254741 2 :=
  clearY (a:=16530836979321280) (b:=64892467599) (by decide +kernel)
    (notNecessary (fs:=[]) (gs:=[(254741, 1), (84913, 1), (3, 2), (2, 3)]) (ds:=starts254744_254741_2_0)
      (by decide +kernel)
      check254744_254741_2_0)

theorem free254744_254741_3 : FreeY 254744 254741 3 :=
  clearY (a:=200523775655446932480) (b:=787167262798403) (by decide +kernel)
    (notNecessary (fs:=[]) (gs:=[(254741, 1), (84913, 1), (241, 1), (151, 1), (3, 1), (2, 3)]) (ds:=starts254744_254741_3_0)
      (by decide +kernel)
      check254744_254741_3_0)

theorem free254744_254741_4 : FreeY 254744 254741 4 :=
  clearY (a:=10216044693562923779672064) (b:=40103810537790237641) (by decide +kernel)
    (notNecessary (fs:=[]) (gs:=[(254741, 1), (84913, 1), (3919, 1), (241, 1), (151, 1), (13, 1), (3, 1), (2, 3)]) (ds:=starts254744_254741_4_0)
      (by decide +kernel)
      check254744_254741_4_0)

theorem free254744_254741_5 : FreeY 254744 254741 5 :=
  clearY (a:=867451165626890233414474735616) (b:=3405254656574306868334951) (by decide +kernel)
    (notNecessary (fs:=[(254741, 1), (84913, 1)]) (gs:=[(3919, 1), (241, 1), (151, 1), (109, 1), (41, 1), (19, 1), (13, 1), (3, 1), (2, 3)]) (ds:=starts254744_254741_5_0)
      (by decide +kernel)
      check254744_254741_5_0)

theorem free254744_254741_6 : FreeY 254744 254741 6 :=
  clearY (a:=220965835420137749157669149403463680) (b:=867423923923829762877830403181) (by decide +kernel)
    (notNecessary (fs:=[(254741, 1), (254731, 1), (84913, 1)]) (gs:=[(3919, 1), (241, 1), (151, 1), (109, 1), (41, 1), (19, 1), (13, 1), (3, 1), (2, 3)]) (ds:=starts254744_254741_6_0)
      (by decide +kernel)
      check254744_254741_6_0)

theorem free254744_254741_7 : FreeY 254744 254741 7 :=
  clearY (a:=56286185324900848567434747089245496279040) (b:=220958028717193231668106860771892949) (by decide +kernel)
    (notNecessary (fs:=[(254741, 1), (254731, 1), (254729, 1), (84913, 1)]) (gs:=[(3919, 1), (241, 1), (151, 1), (109, 1), (41, 1), (19, 1), (13, 1), (3, 1), (2, 3)]) (ds:=starts254744_254741_7_0 ++ starts254744_254741_7_1)
      (by decide +kernel)
      (ClearList.join check254744_254741_7_0 check254744_254741_7_1))

theorem eight254744_254741 : firstEight 254744 254741 :=
  assemble (by decide) (by decide)
    free254744_254741_2 free254744_254741_3 free254744_254741_4 free254744_254741_5 free254744_254741_6 free254744_254741_7
end More67
