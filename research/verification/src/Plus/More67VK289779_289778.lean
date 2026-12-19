import Plus.More67Short
import Plus.More67VD021
import Plus.More67VD022
import Plus.More67VD023
namespace More67
set_option maxHeartbeats 12000000
set_option maxRecDepth 7000
theorem free289779_289778_2 : FreeY 289779 289778 2 :=
  clearY (a:=8110926783993775) (b:=27990236576) (by decide +kernel)
    (notNecessary (fs:=[]) (gs:=[(144889, 1), (6037, 1), (3, 1), (2, 8)]) (ds:=starts289779_289778_2_0)
      (by decide +kernel)
      check289779_289778_2_0)

theorem free289779_289778_3 : FreeY 289779 289778 3 :=
  clearY (a:=2350327586978228163075) (b:=8110842813573824) (by decide +kernel)
    (notNecessary (fs:=[]) (gs:=[(144889, 1), (144887, 1), (6037, 1), (3, 1), (2, 9)]) (ds:=starts289779_289778_3_0)
      (by decide +kernel)
      check289779_289778_3_0)

theorem free289779_289778_4 : FreeY 289779 289778 4 :=
  clearY (a:=97293825029466879006057975) (b:=335756449110702018304) (by decide +kernel)
    (notNecessary (fs:=[]) (gs:=[(144889, 1), (144887, 1), (6037, 1), (131, 1), (79, 1), (3, 1), (2, 11)]) (ds:=starts289779_289778_4_0)
      (by decide +kernel)
      check289779_289778_4_0)

theorem free289779_289778_5 : FreeY 289779 289778 5 :=
  clearY (a:=1879515625664239204180427557185) (b:=6486143083920541589596672) (by decide +kernel)
    (notNecessary (fs:=[(144889, 1), (144887, 1)]) (gs:=[(6037, 1), (743, 1), (131, 1), (79, 1), (13, 1), (3, 1), (2, 12)]) (ds:=starts289779_289778_5_0)
      (by decide +kernel)
      check289779_289778_5_0)

theorem free289779_289778_6 : FreeY 289779 289778 6 :=
  clearY (a:=544621604301849601477749951962825895) (b:=1879476709141487495334248452096) (by decide +kernel)
    (notNecessary (fs:=[(144889, 1), (144887, 1), (6037, 1), (1249, 1)]) (gs:=[(743, 1), (131, 1), (79, 1), (29, 1), (13, 1), (3, 1), (2, 15)]) (ds:=starts289779_289778_6_0)
      (by decide +kernel)
      check289779_289778_6_0)

theorem free289779_289778_7 : FreeY 289779 289778 7 :=
  clearY (a:=157812279170525449772200214830508245464675) (b:=544608448101092265573023836970049536) (by decide +kernel)
    (notNecessary (fs:=[(144889, 1), (144887, 1), (144883, 1), (6037, 1), (1249, 1)]) (gs:=[(743, 1), (131, 1), (79, 1), (29, 1), (13, 1), (3, 1), (2, 16)]) (ds:=starts289779_289778_7_0 ++ starts289779_289778_7_1 ++ starts289779_289778_7_2)
      (by decide +kernel)
      (ClearList.join (ClearList.join check289779_289778_7_0 check289779_289778_7_1) check289779_289778_7_2))

theorem eight289779_289778 : firstEight 289779 289778 :=
  assemble (by decide) (by decide)
    free289779_289778_2 free289779_289778_3 free289779_289778_4 free289779_289778_5 free289779_289778_6 free289779_289778_7
end More67
