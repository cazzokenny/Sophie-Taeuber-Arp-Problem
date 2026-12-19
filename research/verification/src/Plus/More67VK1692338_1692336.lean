import Plus.More67Short
import Plus.More67VD153
import Plus.More67VD154
import Plus.More67VD155
import Plus.More67VD156
import Plus.More67VD157
namespace More67
set_option maxHeartbeats 12000000
set_option maxRecDepth 7000
theorem free1692338_1692336_2 : FreeY 1692338 1692336 2 :=
  clearY (a:=807807749999882265) (b:=477332958704) (by decide +kernel)
    (notNecessary (fs:=[]) (gs:=[(35257, 1), (1109, 1), (109, 1), (7, 1), (3, 1), (2, 7)]) (ds:=starts1692338_1692336_2_0)
      (by decide +kernel)
      check1692338_1692336_2_0)

theorem free1692338_1692336_3 : FreeY 1692338 1692336 3 :=
  clearY (a:=1367078097365050753409715) (b:=807805840669457728) (by decide +kernel)
    (notNecessary (fs:=[]) (gs:=[(423083, 1), (35257, 1), (1109, 1), (109, 1), (7, 1), (3, 1), (2, 9)]) (ds:=starts1692338_1692336_3_0)
      (by decide +kernel)
      check1692338_1692336_3_0)

theorem free1692338_1692336_4 : FreeY 1692338 1692336 4 :=
  clearY (a:=154236393962379931764473971749) (b:=91138270556009559788416) (by decide +kernel)
    (notNecessary (fs:=[(423083, 1), (35257, 1)]) (gs:=[(2969, 1), (1109, 1), (109, 1), (19, 1), (7, 1), (3, 1), (2, 10)]) (ds:=starts1692338_1692336_4_0)
      (by decide +kernel)
      check1692338_1692336_4_0)

theorem free1692338_1692336_5 : FreeY 1692338 1692336 5 :=
  clearY (a:=37288344840738934683310991884009989) (b:=22033692447644363756801496064) (by decide +kernel)
    (notNecessary (fs:=[(423083, 1), (35257, 1), (19231, 1)]) (gs:=[(2969, 1), (1109, 1), (109, 1), (19, 1), (11, 1), (3, 1), (2, 13)]) (ds:=starts1692338_1692336_5_0)
      (by decide +kernel)
      check1692338_1692336_5_0)

theorem free1692338_1692336_6 : FreeY 1692338 1692336 6 :=
  clearY (a:=63103998182603517637934274340107204634425) (b:=37288190605152195539092848628004864) (by decide +kernel)
    (notNecessary (fs:=[(423083, 1), (35257, 1), (19231, 1), (2969, 1), (2357, 1)]) (gs:=[(1109, 1), (359, 1), (109, 1), (19, 1), (11, 1), (3, 1), (2, 14)]) (ds:=starts1692338_1692336_6_0 ++ starts1692338_1692336_6_1)
      (by decide +kernel)
      (ClearList.join check1692338_1692336_6_0 check1692338_1692336_6_1))

theorem free1692338_1692336_7 : FreeY 1692338 1692336 7 :=
  clearY (a:=11865816390708681419953538328230360540949335475) (b:=7011522208630398240388862884615522607104) (by decide +kernel)
    (notNecessary (fs:=[(423083, 1), (35257, 1), (19231, 1), (2969, 1), (2357, 1), (1621, 1), (1109, 1)]) (gs:=[(359, 1), (109, 1), (29, 1), (19, 1), (11, 1), (3, 1), (2, 16)]) (ds:=starts1692338_1692336_7_0 ++ starts1692338_1692336_7_1 ++ starts1692338_1692336_7_2 ++ starts1692338_1692336_7_3 ++ starts1692338_1692336_7_4 ++ starts1692338_1692336_7_5 ++ starts1692338_1692336_7_6 ++ starts1692338_1692336_7_7 ++ starts1692338_1692336_7_8)
      (by decide +kernel)
      (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join check1692338_1692336_7_0 check1692338_1692336_7_1) check1692338_1692336_7_2) check1692338_1692336_7_3) check1692338_1692336_7_4) check1692338_1692336_7_5) check1692338_1692336_7_6) check1692338_1692336_7_7) check1692338_1692336_7_8))

theorem eight1692338_1692336 : firstEight 1692338 1692336 :=
  assemble (by decide) (by decide)
    free1692338_1692336_2 free1692338_1692336_3 free1692338_1692336_4 free1692338_1692336_5 free1692338_1692336_6 free1692338_1692336_7
end More67
