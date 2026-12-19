import Plus.More67Short
import Plus.More67VD010
import Plus.More67VD011
import Plus.More67VD012
namespace More67
set_option maxHeartbeats 12000000
set_option maxRecDepth 7000
theorem free289779_289776_2 : FreeY 289779 289776 2 :=
  clearY (a:=8110814823047475) (b:=27989850208) (by decide +kernel)
    (notNecessary (fs:=[]) (gs:=[(144887, 1), (6037, 1), (3, 1), (2, 8)]) (ds:=starts289779_289776_2_0)
      (by decide +kernel)
      check289779_289776_2_0)

theorem free289779_289776_3 : FreeY 289779 289776 3 :=
  clearY (a:=335754131727041411175) (b:=1158667839210368) (by decide +kernel)
    (notNecessary (fs:=[]) (gs:=[(144887, 1), (6037, 1), (131, 1), (79, 1), (3, 1), (2, 10)]) (ds:=starts289779_289776_3_0)
      (by decide +kernel)
      check289779_289776_3_0)

theorem free289779_289776_4 : FreeY 289779 289776 4 :=
  clearY (a:=6486075933094204178317905) (b:=22383145317865889024) (by decide +kernel)
    (notNecessary (fs:=[(144887, 1)]) (gs:=[(6037, 1), (743, 1), (131, 1), (79, 1), (13, 1), (3, 1), (2, 11)]) (ds:=starts289779_289776_4_0)
      (by decide +kernel)
      check289779_289776_4_0)

theorem free289779_289776_5 : FreeY 289779 289776 5 :=
  clearY (a:=1879450764904908262138644378135) (b:=6485919252467362930706432) (by decide +kernel)
    (notNecessary (fs:=[(144887, 1), (6037, 1), (1249, 1)]) (gs:=[(743, 1), (131, 1), (79, 1), (29, 1), (13, 1), (3, 1), (2, 14)]) (ds:=starts289779_289776_5_0)
      (by decide +kernel)
      check289779_289776_5_0)

theorem free289779_289776_6 : FreeY 289779 289776 6 :=
  clearY (a:=544599050892670742578604288230288275) (b:=1879398878110457886979079974912) (by decide +kernel)
    (notNecessary (fs:=[(144887, 1), (144883, 1), (6037, 1), (1249, 1)]) (gs:=[(743, 1), (131, 1), (79, 1), (29, 1), (13, 1), (3, 1), (2, 15)]) (ds:=starts289779_289776_6_0)
      (by decide +kernel)
      check289779_289776_6_0)

theorem free289779_289776_7 : FreeY 289779 289776 7 :=
  clearY (a:=17533850531534772486867123818941446825425) (b:=60509126279644302129178458872266752) (by decide +kernel)
    (notNecessary (fs:=[(144887, 1), (144883, 1), (6037, 1), (2683, 1), (1249, 1), (743, 1)]) (gs:=[(131, 1), (79, 1), (29, 1), (13, 1), (3, 2), (2, 17)]) (ds:=starts289779_289776_7_0 ++ starts289779_289776_7_1 ++ starts289779_289776_7_2 ++ starts289779_289776_7_3)
      (by decide +kernel)
      (ClearList.join (ClearList.join (ClearList.join check289779_289776_7_0 check289779_289776_7_1) check289779_289776_7_2) check289779_289776_7_3))

theorem eight289779_289776 : firstEight 289779 289776 :=
  assemble (by decide) (by decide)
    free289779_289776_2 free289779_289776_3 free289779_289776_4 free289779_289776_5 free289779_289776_6 free289779_289776_7
end More67
