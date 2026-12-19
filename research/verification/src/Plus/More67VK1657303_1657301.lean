import Plus.More67Short
import Plus.More67VD105
import Plus.More67VD106
import Plus.More67VD107
import Plus.More67VD108
import Plus.More67VD109
namespace More67
set_option maxHeartbeats 12000000
set_option maxRecDepth 7000
theorem free1657303_1657301_2 : FreeY 1657303 1657301 2 :=
  clearY (a:=4552014671150346200) (b:=2746643289999) (by decide +kernel)
    (notNecessary (fs:=[]) (gs:=[(78919, 1), (3181, 1), (521, 1), (7, 1), (3, 2), (2, 3)]) (ds:=starts1657303_1657301_2_0)
      (by decide +kernel)
      check1657303_1657301_2_0)

theorem free1657303_1657301_3 : FreeY 1657303 1657301 3 :=
  clearY (a:=2514678568812928051958400) (b:=1517334561528490901) (by decide +kernel)
    (notNecessary (fs:=[]) (gs:=[(78919, 1), (11923, 1), (3181, 1), (521, 1), (139, 1), (7, 1), (3, 1), (2, 3)]) (ds:=starts1657303_1657301_3_0)
      (by decide +kernel)
      check1657303_1657301_3_0)

theorem free1657303_1657301_4 : FreeY 1657303 1657301 4 :=
  clearY (a:=833512340804450556588468913920) (b:=502934196429672065554559) (by decide +kernel)
    (notNecessary (fs:=[(78919, 1)]) (gs:=[(11923, 1), (3181, 1), (719, 1), (521, 1), (461, 1), (139, 1), (7, 1), (3, 1), (2, 3)]) (ds:=starts1657303_1657301_4_0)
      (by decide +kernel)
      check1657303_1657301_4_0)

theorem free1657303_1657301_5 : FreeY 1657303 1657301 5 :=
  clearY (a:=65779682586499498658553182061347840) (b:=39690920152548595549481511847) (by decide +kernel)
    (notNecessary (fs:=[(78919, 1), (50221, 1)]) (gs:=[(11923, 1), (3181, 1), (719, 1), (521, 1), (461, 1), (139, 1), (11, 1), (3, 1), (2, 3)]) (ds:=starts1657303_1657301_5_0)
      (by decide +kernel)
      check1657303_1657301_5_0)

theorem free1657303_1657301_6 : FreeY 1657303 1657301 6 :=
  clearY (a:=109016010153779754131833603098451161753600) (b:=65779404750537414466795764250426477) (by decide +kernel)
    (notNecessary (fs:=[(78919, 1), (50221, 1), (11923, 1), (3181, 1), (719, 1)]) (gs:=[(521, 1), (461, 1), (277, 1), (193, 1), (139, 1), (31, 1), (11, 1), (3, 1), (2, 3)]) (ds:=starts1657303_1657301_6_0 ++ starts1657303_1657301_6_1)
      (by decide +kernel)
      (ClearList.join check1657303_1657301_6_0 check1657303_1657301_6_1))

theorem free1657303_1657301_7 : FreeY 1657303 1657301 7 :=
  clearY (a:=180670925435737341165638248411825928960300236800) (b:=109015483919613401084261485338825045640853) (by decide +kernel)
    (notNecessary (fs:=[(78919, 1), (50221, 1), (12097, 1), (11923, 1), (3181, 1), (719, 1), (521, 1)]) (gs:=[(461, 1), (277, 1), (193, 1), (139, 1), (137, 1), (31, 1), (11, 1), (3, 1), (2, 3)]) (ds:=starts1657303_1657301_7_0 ++ starts1657303_1657301_7_1 ++ starts1657303_1657301_7_2 ++ starts1657303_1657301_7_3 ++ starts1657303_1657301_7_4 ++ starts1657303_1657301_7_5 ++ starts1657303_1657301_7_6 ++ starts1657303_1657301_7_7)
      (by decide +kernel)
      (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join (ClearList.join check1657303_1657301_7_0 check1657303_1657301_7_1) check1657303_1657301_7_2) check1657303_1657301_7_3) check1657303_1657301_7_4) check1657303_1657301_7_5) check1657303_1657301_7_6) check1657303_1657301_7_7))

theorem eight1657303_1657301 : firstEight 1657303 1657301 :=
  assemble (by decide) (by decide)
    free1657303_1657301_2 free1657303_1657301_3 free1657303_1657301_4 free1657303_1657301_5 free1657303_1657301_6 free1657303_1657301_7
end More67
