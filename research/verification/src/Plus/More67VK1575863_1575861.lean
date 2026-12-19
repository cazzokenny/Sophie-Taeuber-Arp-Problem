import Plus.More67Short
import Plus.More67VD076
import Plus.More67VD077
import Plus.More67VD078
import Plus.More67VD079
import Plus.More67VD080
import Plus.More67VD081
namespace More67
set_option maxHeartbeats 12000000
set_option maxRecDepth 7000
theorem free1575863_1575861_2 : FreeY 1575863 1575861 2 :=
  clearY (a:=1304463455357113480) (b:=827778246533) (by decide +kernel)
    (notNecessary (fs:=[]) (gs:=[(75041, 1), (3761, 1), (419, 1), (7, 1), (3, 1), (2, 3)]) (ds:=starts1575863_1575861_2_0)
      (by decide +kernel)
      check1575863_1575861_2_0)

theorem free1575863_1575861_3 : FreeY 1575863 1575861 3 :=
  clearY (a:=2055646562905239420138880) (b:=1304460144246753781) (by decide +kernel)
    (notNecessary (fs:=[]) (gs:=[(75041, 1), (9109, 1), (3761, 1), (419, 1), (173, 1), (7, 1), (3, 1), (2, 3)]) (ds:=starts1575863_1575861_3_0)
      (by decide +kernel)
      check1575863_1575861_3_0)

theorem free1575863_1575861_4 : FreeY 1575863 1575861 4 :=
  clearY (a:=92554253106870661748100988672) (b:=58732572588913376558793) (by decide +kernel)
    (notNecessary (fs:=[(75041, 1)]) (gs:=[(9109, 1), (3761, 1), (1297, 1), (419, 1), (173, 1), (3, 6), (2, 3)]) (ds:=starts1575863_1575861_4_0)
      (by decide +kernel)
      check1575863_1575861_4_0)

theorem free1575863_1575861_5 : FreeY 1575863 1575861 5 :=
  clearY (a:=48617268288989448685689479733582848) (b:=30851300237318970396767875143) (by decide +kernel)
    (notNecessary (fs:=[(75041, 1), (9109, 1), (5689, 1)]) (gs:=[(3761, 1), (1297, 1), (419, 1), (277, 1), (173, 1), (3, 5), (2, 3)]) (ds:=starts1575863_1575861_5_0)
      (by decide +kernel)
      check1575863_1575861_5_0)

theorem free1575863_1575861_6 : FreeY 1575863 1575861 6 :=
  clearY (a:=76613522233204022711343766638166531020800) (b:=48617052330279336818717052811971693) (by decide +kernel)
    (notNecessary (fs:=[(75041, 1), (21587, 1), (9109, 1), (5689, 1), (3761, 1)]) (gs:=[(1297, 1), (419, 1), (277, 1), (173, 1), (73, 1), (3, 5), (2, 3)]) (ds:=starts1575863_1575861_6_0 ++ starts1575863_1575861_6_1)
      (by decide +kernel)
      (ClearList.join check1575863_1575861_6_0 check1575863_1575861_6_1))

theorem free1575863_1575861_7 : FreeY 1575863 1575861 7 :=
  clearY (a:=10975569616740917525602331997201950143278694400) (b:=6964830299783487513312586268790252767487) (by decide +kernel)
    (notNecessary (fs:=[(75041, 1), (21587, 1), (9109, 1), (5689, 1), (3761, 1), (1297, 1), (419, 1), (277, 1)]) (gs:=[(173, 1), (73, 1), (53, 2), (17, 1), (3, 6), (2, 3)]) (ds:=starts1575863_1575861_7_0 ++ starts1575863_1575861_7_1 ++ starts1575863_1575861_7_2 ++ starts1575863_1575861_7_3 ++ starts1575863_1575861_7_4 ++ starts1575863_1575861_7_5 ++ starts1575863_1575861_7_6 ++ starts1575863_1575861_7_7 ++ starts1575863_1575861_7_8 ++ starts1575863_1575861_7_9)
      (by decide +kernel)
      (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join check1575863_1575861_7_0 check1575863_1575861_7_1) check1575863_1575861_7_2) check1575863_1575861_7_3) check1575863_1575861_7_4) check1575863_1575861_7_5) check1575863_1575861_7_6) check1575863_1575861_7_7) check1575863_1575861_7_8) check1575863_1575861_7_9))

theorem eight1575863_1575861 : firstEight 1575863 1575861 :=
  assemble (by decide) (by decide)
    free1575863_1575861_2 free1575863_1575861_3 free1575863_1575861_4 free1575863_1575861_5 free1575863_1575861_6 free1575863_1575861_7
end More67
