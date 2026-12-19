import Plus.FiveFinal
import Plus.SixTree11
import Plus.SixEqual0
import Plus.SixEqual1
import Plus.SixEqual2
import Plus.SixEqual3
import Plus.SixProof00
import Plus.SixProof01
import Plus.SixProof02
import Plus.SixProof03
import Plus.SixProof04
import Plus.SixProof05
import Plus.SixProof06
import Plus.SixProof07
import Plus.SixProof08
import Plus.SixProof09
import Plus.SixProof10
import Plus.SixProof11
import Plus.SixProof12
import Plus.SixProof13
import Plus.SixProof14
import Plus.SixProof15
import Plus.SixProof16
import Plus.SixProof17
import Plus.SixProof18
import Plus.SixProof19
import Plus.SixProof20
import Plus.SixProof21
import Plus.SixProof22
import Plus.SixProof23
import Plus.SixProof24
import Plus.SixProof25
import Plus.SixProof26
import Plus.SixProof27
import Plus.SixProof28
import Plus.SixProof29
import Plus.SixProof30
import Plus.SixProof31
import Plus.SixProof32
import Plus.SixProof33
import Plus.SixProof34
import Plus.SixProof35
import Plus.SixProof36
import Plus.SixProof37
import Plus.SixProof38
import Plus.SixProof39
import Plus.SixProof40
import Plus.SixProof41
import Plus.SixProof42
import Plus.SixProof43
import Plus.SixProof44
import Plus.SixProof45
import Plus.SixProof46
import Plus.SixProof47
import Plus.SixProof48
import Plus.SixProof49
import Plus.SixProof50
import Plus.SixProof51
import Plus.SixProof52
import Plus.SixProof53
import Plus.SixProof54
import Plus.SixProof55
import Plus.SixProof56
import Plus.SixProof57
import Plus.SixProof58
import Plus.SixProof59
import Plus.SixProof60
import Plus.SixProof61
open Poly Junction Peel Few HalfNet
namespace SixTiles
set_option maxHeartbeats 50000000
variable {s : Int} {a b c d e f : Box}

/-- Uniform exclusion of six pairwise noncongruent equal-area convex grid cells. -/
theorem noSix : ¬ Attainable 6 := by
  intro h
  obtain ⟨s,g⟩ := sixReduction h
  cases g with
  | res0 g h0 h2 h5 h9 h12 h13 h14 => exact Case000.exclude g h0 h2 h5 h9 h12 h13 h14
  | res1 g h0 h2 h5 h9 h11 h12 h13 h14 => exact Case001.exclude g h0 h2 h5 h9 h11 h12 h13 h14
  | res2 g h0 h2 h5 h9 h11 h12 h13 h14 => exact Case002.exclude g h0 h2 h5 h9 h11 h12 h13 h14
  | res3 g h0 h2 h5 h8 h9 h10 h11 h12 h14 => exact Case003.exclude g h0 h2 h5 h8 h9 h10 h11 h12 h14
  | res4 g h0 h2 h5 h9 h10 h11 h12 h13 h14 => exact Case004.exclude g h0 h2 h5 h9 h10 h11 h12 h13 h14
  | res5 g h0 h2 h5 h9 h10 h11 h12 h13 h14 => exact Case005.exclude g h0 h2 h5 h9 h10 h11 h12 h13 h14
  | res6 g h0 h2 h5 h8 h9 h10 h11 h12 h14 => exact Case006.exclude g h0 h2 h5 h8 h9 h10 h11 h12 h14
  | res7 g h0 h2 h5 h8 h9 h10 h11 h12 h14 => exact Case007.exclude g h0 h2 h5 h8 h9 h10 h11 h12 h14
  | res8 g h0 h2 h5 h8 h9 h10 h11 h12 h14 => exact Case008.exclude g h0 h2 h5 h8 h9 h10 h11 h12 h14
  | res9 g h0 h2 h5 h8 h9 h10 h11 h12 h13 => exact Case009.exclude g h0 h2 h5 h8 h9 h10 h11 h12 h13
  | res10 g h0 h2 h5 h8 h9 h10 h11 h12 h13 => exact Case010.exclude g h0 h2 h5 h8 h9 h10 h11 h12 h13
  | res11 g h0 h2 h5 h8 h9 h10 h11 h12 h13 => exact Case011.exclude g h0 h2 h5 h8 h9 h10 h11 h12 h13
  | res12 g h0 h2 h5 h8 h9 h10 h11 h12 h13 => exact Case012.exclude g h0 h2 h5 h8 h9 h10 h11 h12 h13
  | res13 g h0 h2 h5 h8 h9 h11 h12 h13 => exact Case013.exclude g h0 h2 h5 h8 h9 h11 h12 h13
  | res14 g h0 h2 h5 h8 h9 h10 h11 h12 h14 => exact Case014.exclude g h0 h2 h5 h8 h9 h10 h11 h12 h14
  | res15 g h0 h2 h5 h9 h10 h11 h12 h13 h14 => exact Case015.exclude g h0 h2 h5 h9 h10 h11 h12 h13 h14
  | res16 g h0 h2 h5 h8 h9 h10 h11 h12 h14 => exact Case016.exclude g h0 h2 h5 h8 h9 h10 h11 h12 h14
  | res17 g h0 h2 h5 h8 h9 h10 h11 h12 h14 => exact Case017.exclude g h0 h2 h5 h8 h9 h10 h11 h12 h14
  | res18 g h0 h2 h5 h8 h9 h10 h11 h14 => exact Case018.exclude g h0 h2 h5 h8 h9 h10 h11 h14
  | res19 g h0 h2 h5 h7 h8 h9 h10 h11 h12 => exact Case019.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12
  | res20 g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13 => exact Case020.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13
  | res21 g h0 h2 h5 h7 h8 h9 h10 h11 h12 => exact Case021.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12
  | res22 g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13 => exact Case022.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13
  | res23 g h0 h2 h5 h7 h8 h9 h10 h11 h12 => exact Case023.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12
  | res24 g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13 => exact Case024.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13
  | res25 g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13 => exact Case025.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13
  | res26 g h0 h2 h5 h7 h8 h9 h11 h12 h13 => exact Case026.exclude g h0 h2 h5 h7 h8 h9 h11 h12 h13
  | res27 g h0 h2 h5 h7 h8 h9 h11 h12 h13 => exact Case027.exclude g h0 h2 h5 h7 h8 h9 h11 h12 h13
  | res28 g h0 h2 h5 h7 h8 h9 h11 h13 h14 => exact Case028.exclude g h0 h2 h5 h7 h8 h9 h11 h13 h14
  | res29 g h0 h2 h5 h7 h8 h9 h10 h11 h14 => exact Case029.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h14
  | res30 g h0 h2 h5 h8 h9 h10 h11 h12 h14 => exact Case030.exclude g h0 h2 h5 h8 h9 h10 h11 h12 h14
  | res31 g h0 h2 h5 h8 h9 h10 h11 h12 h14 => exact Case031.exclude g h0 h2 h5 h8 h9 h10 h11 h12 h14
  | res32 g h0 h2 h5 h8 h9 h10 h11 h14 => exact Case032.exclude g h0 h2 h5 h8 h9 h10 h11 h14
  | res33 g h0 h2 h5 h7 h8 h9 h10 h11 h14 => exact Case033.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h14
  | res34 g h0 h2 h5 h7 h8 h9 h10 h11 h12 => exact Case034.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12
  | res35 g h0 h2 h5 h7 h8 h9 h10 h11 h12 => exact Case035.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12
  | res36 g h0 h2 h5 h7 h8 h9 h10 h11 h12 => exact Case036.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12
  | res37 g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13 => exact Case037.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13
  | res38 g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13 => exact Case038.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13
  | res39 g h0 h2 h5 h7 h8 h9 h11 h12 h13 => exact Case039.exclude g h0 h2 h5 h7 h8 h9 h11 h12 h13
  | res40 g h0 h2 h5 h7 h8 h9 h10 h11 h13 h14 => exact Case040.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h13 h14
  | res41 g h0 h2 h5 h7 h8 h9 h10 h11 h14 => exact Case041.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h14
  | res42 g h0 h2 h5 h7 h8 h9 h11 h12 h13 => exact Case042.exclude g h0 h2 h5 h7 h8 h9 h11 h12 h13
  | res43 g h0 h2 h5 h7 h8 h9 h11 h13 h14 => exact Case043.exclude g h0 h2 h5 h7 h8 h9 h11 h13 h14
  | res44 g h0 h2 h5 h8 h9 h10 h11 h14 => exact Case044.exclude g h0 h2 h5 h8 h9 h10 h11 h14
  | res45 g h0 h2 h5 h7 h8 h9 h10 h11 h14 => exact Case045.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h14
  | res46 g h0 h2 h5 h7 h8 h9 h10 h11 h14 => exact Case046.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h14
  | res47 g h0 h2 h5 h7 h8 h9 h10 h11 h12 => exact Case047.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12
  | res48 g h0 h2 h5 h7 h8 h9 h10 h11 h12 => exact Case048.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12
  | res49 g h0 h5 h7 h8 h9 h10 h11 h12 => exact Case049.exclude g h0 h5 h7 h8 h9 h10 h11 h12
  | res50 g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13 => exact Case050.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13
  | res51 g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13 => exact Case051.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13
  | res52 g h0 h2 h5 h7 h8 h9 h11 h12 h13 => exact Case052.exclude g h0 h2 h5 h7 h8 h9 h11 h12 h13
  | res53 g h0 h2 h5 h7 h8 h9 h11 h12 h13 => exact Case053.exclude g h0 h2 h5 h7 h8 h9 h11 h12 h13
  | res54 g h0 h2 h5 h8 h9 h10 h11 h12 h14 => exact Case054.exclude g h0 h2 h5 h8 h9 h10 h11 h12 h14
  | res55 g h0 h2 h5 h7 h8 h9 h10 h11 h12 => exact Case055.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12
  | res56 g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13 => exact Case056.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13
  | res57 g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13 => exact Case057.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13
  | res58 g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13 => exact Case058.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13
  | res59 g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13 => exact Case059.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13
  | res60 g h0 h2 h5 h7 h8 h9 h11 h12 h13 => exact Case060.exclude g h0 h2 h5 h7 h8 h9 h11 h12 h13
  | res61 g h0 h2 h5 h7 h8 h9 h11 h12 h13 => exact Case061.exclude g h0 h2 h5 h7 h8 h9 h11 h12 h13
  | res62 g h0 h2 h5 h6 h7 h8 h9 h13 h14 => exact Case062.exclude g h0 h2 h5 h6 h7 h8 h9 h13 h14
  | res63 g h0 h2 h5 h7 h8 h9 h10 h11 h14 => exact Case063.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h14
  | res64 g h0 h2 h5 h9 h10 h11 h12 h13 h14 => exact Case064.exclude g h0 h2 h5 h9 h10 h11 h12 h13 h14
  | res65 g h0 h2 h5 h9 h10 h11 h12 h14 => exact Case065.exclude g h0 h2 h5 h9 h10 h11 h12 h14
  | res66 g h0 h2 h5 h7 h8 h9 h10 h11 h12 => exact Case066.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12
  | res67 g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13 => exact Case067.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13
  | res68 g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13 => exact Case068.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13
  | res69 g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13 => exact Case069.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13
  | res70 g h0 h2 h5 h7 h8 h9 h11 h12 h13 => exact Case070.exclude g h0 h2 h5 h7 h8 h9 h11 h12 h13
  | res71 g h0 h2 h5 h7 h8 h9 h10 h11 h14 => exact Case071.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h14
  | res72 g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13 => exact Case072.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13
  | res73 g h0 h2 h5 h6 h7 h8 h9 h11 h12 h13 => exact Case073.exclude g h0 h2 h5 h6 h7 h8 h9 h11 h12 h13
  | res74 g h0 h2 h5 h6 h7 h8 h9 h13 h14 => exact Case074.exclude g h0 h2 h5 h6 h7 h8 h9 h13 h14
  | res75 g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 h13 => exact Case075.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 h13
  | res76 g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 h13 => exact Case076.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 h13
  | res77 g h0 h2 h5 h6 h7 h8 h9 h11 h12 h13 => exact Case077.exclude g h0 h2 h5 h6 h7 h8 h9 h11 h12 h13
  | res78 g h0 h2 h5 h6 h7 h8 h9 h11 h12 h13 => exact Case078.exclude g h0 h2 h5 h6 h7 h8 h9 h11 h12 h13
  | res79 g h0 h2 h5 h6 h7 h8 h9 h13 h14 => exact Case079.exclude g h0 h2 h5 h6 h7 h8 h9 h13 h14
  | res80 g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 h13 => exact Case080.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 h13
  | res81 g h0 h2 h5 h6 h7 h8 h12 h13 h14 => exact Case081.exclude g h0 h2 h5 h6 h7 h8 h12 h13 h14
  | res82 g h0 h2 h5 h6 h7 h8 h11 h12 h13 => exact Case082.exclude g h0 h2 h5 h6 h7 h8 h11 h12 h13
  | res83 g h0 h2 h5 h6 h7 h8 h9 h11 h12 h13 => exact Case083.exclude g h0 h2 h5 h6 h7 h8 h9 h11 h12 h13
  | res84 g h0 h2 h5 h7 h8 h9 h10 h11 h14 => exact Case084.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h14
  | res85 g h0 h2 h5 h7 h8 h9 h10 h11 h14 => exact Case085.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h14
  | res86 g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 h13 => exact Case086.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 h13
  | res87 g h0 h2 h4 h5 h9 h10 h11 h13 h14 => exact Case087.exclude g h0 h2 h4 h5 h9 h10 h11 h13 h14
  | res88 g h0 h2 h4 h5 h9 h10 h11 h13 h14 => exact Case088.exclude g h0 h2 h4 h5 h9 h10 h11 h13 h14
  | res89 g h0 h2 h4 h5 h9 h10 h11 h13 h14 => exact Case089.exclude g h0 h2 h4 h5 h9 h10 h11 h13 h14
  | res90 g h0 h2 h4 h5 h9 h10 h11 h13 h14 => exact Case090.exclude g h0 h2 h4 h5 h9 h10 h11 h13 h14
  | res91 g h0 h2 h5 h9 h10 h11 h13 h14 => exact Case091.exclude g h0 h2 h5 h9 h10 h11 h13 h14
  | res92 g h0 h2 h4 h5 h7 h9 h10 h11 h14 => exact Case092.exclude g h0 h2 h4 h5 h7 h9 h10 h11 h14
  | res93 g h0 h2 h4 h5 h9 h10 h11 h13 h14 => exact Case093.exclude g h0 h2 h4 h5 h9 h10 h11 h13 h14
  | res94 g h0 h2 h4 h5 h9 h10 h11 h13 h14 => exact Case094.exclude g h0 h2 h4 h5 h9 h10 h11 h13 h14
  | res95 g h0 h2 h4 h5 h9 h10 h11 h14 => exact Case095.exclude g h0 h2 h4 h5 h9 h10 h11 h14
  | res96 g h0 h2 h4 h5 h7 h9 h10 h11 h12 => exact Case096.exclude g h0 h2 h4 h5 h7 h9 h10 h11 h12
  | res97 g h0 h2 h4 h5 h7 h9 h10 h11 h12 => exact Case097.exclude g h0 h2 h4 h5 h7 h9 h10 h11 h12
  | res98 g h0 h4 h5 h7 h9 h10 h11 h12 => exact Case098.exclude g h0 h4 h5 h7 h9 h10 h11 h12
  | res99 g h0 h2 h4 h5 h7 h9 h11 h12 h13 => exact Case099.exclude g h0 h2 h4 h5 h7 h9 h11 h12 h13
  | res100 g h0 h2 h4 h5 h7 h9 h11 h12 h13 => exact Case100.exclude g h0 h2 h4 h5 h7 h9 h11 h12 h13
  | res101 g h0 h2 h5 h7 h8 h9 h11 h13 h14 => exact Case101.exclude g h0 h2 h5 h7 h8 h9 h11 h13 h14
  | res102 g h0 h2 h5 h7 h8 h9 h10 h11 h14 => exact Case102.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h14
  | res103 g h0 h2 h5 h9 h10 h11 h14 => exact Case103.exclude g h0 h2 h5 h9 h10 h11 h14
  | res104 g h0 h2 h5 h7 h8 h9 h10 h11 h14 => exact Case104.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h14
  | res105 g h0 h2 h5 h7 h9 h10 h11 h14 => exact Case105.exclude g h0 h2 h5 h7 h9 h10 h11 h14
  | res106 g h0 h2 h5 h7 h9 h10 h11 h14 => exact Case106.exclude g h0 h2 h5 h7 h9 h10 h11 h14
  | res107 g h0 h2 h5 h7 h8 h9 h11 h12 h13 => exact Case107.exclude g h0 h2 h5 h7 h8 h9 h11 h12 h13
  | res108 g h0 h2 h5 h7 h8 h9 h10 h11 h13 h14 => exact Case108.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h13 h14
  | res109 g h0 h2 h5 h7 h8 h9 h10 h11 h13 h14 => exact Case109.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h13 h14
  | res110 g h0 h2 h5 h7 h8 h9 h10 h11 h13 h14 => exact Case110.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h13 h14
  | res111 g h0 h2 h7 h8 h9 h10 h11 h13 h14 => exact Case111.exclude g h0 h2 h7 h8 h9 h10 h11 h13 h14
  | res112 g h0 h2 h5 h7 h8 h9 h10 h11 h13 h14 => exact Case112.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h13 h14
  | res113 g h0 h2 h7 h8 h9 h10 h11 h13 h14 => exact Case113.exclude g h0 h2 h7 h8 h9 h10 h11 h13 h14
  | res114 g h0 h2 h7 h8 h9 h10 h11 h13 => exact Case114.exclude g h0 h2 h7 h8 h9 h10 h11 h13
  | res115 g h0 h4 h5 h7 h8 h9 h10 h11 h12 h14 => exact Case115.exclude g h0 h4 h5 h7 h8 h9 h10 h11 h12 h14
  | res116 g h0 h4 h5 h7 h8 h9 h10 h11 h12 h14 => exact Case116.exclude g h0 h4 h5 h7 h8 h9 h10 h11 h12 h14
  | res117 g h0 h4 h5 h7 h8 h9 h10 h11 h12 h14 => exact Case117.exclude g h0 h4 h5 h7 h8 h9 h10 h11 h12 h14
  | res118 g h0 h4 h5 h7 h8 h9 h10 h11 h12 h14 => exact Case118.exclude g h0 h4 h5 h7 h8 h9 h10 h11 h12 h14
  | res119 g h0 h2 h4 h5 h7 h8 h9 h11 h12 => exact Case119.exclude g h0 h2 h4 h5 h7 h8 h9 h11 h12
  | res120 g h0 h2 h4 h5 h7 h9 h10 h11 h14 => exact Case120.exclude g h0 h2 h4 h5 h7 h9 h10 h11 h14
  | res121 g h0 h2 h4 h5 h6 h7 h9 h10 h11 => exact Case121.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11
  | res122 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case122.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res123 g h0 h2 h4 h5 h6 h7 h9 h10 h11 => exact Case123.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11
  | res124 g h0 h2 h4 h5 h7 h9 h10 h11 h12 => exact Case124.exclude g h0 h2 h4 h5 h7 h9 h10 h11 h12
  | res125 g h0 h2 h4 h5 h7 h9 h10 h11 h12 => exact Case125.exclude g h0 h2 h4 h5 h7 h9 h10 h11 h12
  | res126 g h0 h2 h4 h5 h7 h9 h11 h12 h13 => exact Case126.exclude g h0 h2 h4 h5 h7 h9 h11 h12 h13
  | res127 g h0 h2 h4 h5 h7 h9 h11 h12 h13 => exact Case127.exclude g h0 h2 h4 h5 h7 h9 h11 h12 h13
  | res128 g h0 h2 h5 h7 h9 h10 h14 => exact Case128.exclude g h0 h2 h5 h7 h9 h10 h14
  | res129 g h0 h2 h4 h5 h7 h9 h10 h11 h14 => exact Case129.exclude g h0 h2 h4 h5 h7 h9 h10 h11 h14
  | res130 g h0 h2 h4 h5 h7 h9 h10 h11 h14 => exact Case130.exclude g h0 h2 h4 h5 h7 h9 h10 h11 h14
  | res131 g h0 h2 h4 h5 h6 h7 h9 h10 h11 => exact Case131.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11
  | res132 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case132.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res133 g h0 h2 h4 h5 h6 h7 h9 h10 h11 => exact Case133.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11
  | res134 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case134.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res135 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case135.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res136 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case136.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res137 g h0 h2 h5 h6 h7 h8 h9 h11 h12 h13 => exact Case137.exclude g h0 h2 h5 h6 h7 h8 h9 h11 h12 h13
  | res138 g h0 h2 h5 h7 h8 h9 h10 h14 => exact Case138.exclude g h0 h2 h5 h7 h8 h9 h10 h14
  | res139 g h0 h2 h5 h7 h8 h9 h10 h11 h14 => exact Case139.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h14
  | res140 g h0 h2 h5 h6 h7 h8 h9 h10 h14 => exact Case140.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h14
  | res141 g h0 h2 h5 h7 h8 h9 h10 h11 h14 => exact Case141.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h14
  | res142 g h0 h2 h5 h6 h7 h8 h9 h10 h11 => exact Case142.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11
  | res143 g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 => exact Case143.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12
  | res144 g h0 h2 h5 h6 h7 h8 h9 h10 h11 => exact Case144.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11
  | res145 g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 => exact Case145.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12
  | res146 g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 => exact Case146.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12
  | res147 g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 => exact Case147.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12
  | res148 g h0 h2 h5 h6 h7 h8 h9 h11 h12 h13 => exact Case148.exclude g h0 h2 h5 h6 h7 h8 h9 h11 h12 h13
  | res149 g h0 h2 h5 h6 h7 h8 h9 h13 h14 => exact Case149.exclude g h0 h2 h5 h6 h7 h8 h9 h13 h14
  | res150 g h0 h2 h5 h6 h7 h8 h9 h11 h12 h13 => exact Case150.exclude g h0 h2 h5 h6 h7 h8 h9 h11 h12 h13
  | res151 g h0 h2 h5 h6 h7 h8 h9 h13 h14 => exact Case151.exclude g h0 h2 h5 h6 h7 h8 h9 h13 h14
  | res152 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case152.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res153 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case153.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res154 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case154.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res155 g h0 h2 h5 h7 h8 h9 h10 h11 h14 => exact Case155.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h14
  | res156 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case156.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res157 g h0 h2 h5 h7 h8 h9 h10 h11 h14 => exact Case157.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h14
  | res158 g h0 h2 h5 h6 h7 h8 h9 h10 h11 => exact Case158.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11
  | res159 g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 => exact Case159.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12
  | res160 g h0 h2 h5 h6 h7 h8 h9 h10 h11 => exact Case160.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11
  | res161 g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 => exact Case161.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12
  | res162 g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 => exact Case162.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12
  | res163 g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 => exact Case163.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12
  | res164 g h0 h2 h5 h6 h7 h8 h9 h11 h12 h13 => exact Case164.exclude g h0 h2 h5 h6 h7 h8 h9 h11 h12 h13
  | res165 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case165.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res166 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case166.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res167 g h0 h2 h5 h6 h7 h8 h10 h12 h13 h14 => exact Case167.exclude g h0 h2 h5 h6 h7 h8 h10 h12 h13 h14
  | res168 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case168.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res169 g h0 h2 h5 h6 h7 h8 h10 h12 h13 h14 => exact Case169.exclude g h0 h2 h5 h6 h7 h8 h10 h12 h13 h14
  | res170 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case170.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res171 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case171.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res172 g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 => exact Case172.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12
  | res173 g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 => exact Case173.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12
  | res174 g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 => exact Case174.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12
  | res175 g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 => exact Case175.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12
  | res176 g h0 h2 h5 h6 h7 h8 h9 h11 h12 => exact Case176.exclude g h0 h2 h5 h6 h7 h8 h9 h11 h12
  | res177 g h0 h2 h5 h6 h7 h8 h10 h12 h13 h14 => exact Case177.exclude g h0 h2 h5 h6 h7 h8 h10 h12 h13 h14
  | res178 g h0 h2 h4 h5 h6 h7 h9 h13 h14 => exact Case178.exclude g h0 h2 h4 h5 h6 h7 h9 h13 h14
  | res179 g h0 h2 h4 h5 h7 h9 h10 h11 h14 => exact Case179.exclude g h0 h2 h4 h5 h7 h9 h10 h11 h14
  | res180 g h0 h2 h4 h5 h6 h7 h9 h10 h14 => exact Case180.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h14
  | res181 g h0 h2 h4 h5 h6 h7 h9 h10 h11 => exact Case181.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11
  | res182 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case182.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res183 g h2 h4 h5 h6 h7 h9 h10 h11 h14 => exact Case183.exclude g h2 h4 h5 h6 h7 h9 h10 h11 h14
  | res184 g h2 h4 h5 h6 h7 h9 h10 h11 h14 => exact Case184.exclude g h2 h4 h5 h6 h7 h9 h10 h11 h14
  | res185 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case185.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res186 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case186.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res187 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case187.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res188 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case188.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res189 g h0 h2 h4 h5 h6 h7 h9 h11 h12 h13 => exact Case189.exclude g h0 h2 h4 h5 h6 h7 h9 h11 h12 h13
  | res190 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case190.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res191 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case191.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res192 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case192.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res193 g h0 h2 h5 h7 h8 h9 h10 h11 h14 => exact Case193.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h14
  | res194 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case194.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res195 g h0 h2 h5 h6 h7 h8 h9 h10 h14 => exact Case195.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h14
  | res196 g h0 h2 h5 h6 h7 h8 h9 h10 h11 => exact Case196.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11
  | res197 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case197.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res198 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case198.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res199 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case199.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res200 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case200.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res201 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case201.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res202 g h0 h2 h5 h6 h7 h8 h9 h11 h12 => exact Case202.exclude g h0 h2 h5 h6 h7 h8 h9 h11 h12
  | res203 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case203.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res204 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case204.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res205 g h0 h2 h5 h6 h7 h8 h10 h12 h13 h14 => exact Case205.exclude g h0 h2 h5 h6 h7 h8 h10 h12 h13 h14
  | res206 g h0 h2 h5 h6 h7 h8 h10 h12 h13 h14 => exact Case206.exclude g h0 h2 h5 h6 h7 h8 h10 h12 h13 h14
  | res207 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case207.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res208 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case208.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res209 g h0 h2 h5 h6 h7 h8 h9 h11 h12 => exact Case209.exclude g h0 h2 h5 h6 h7 h8 h9 h11 h12
  | res210 g h0 h2 h5 h6 h7 h8 h10 h12 h13 h14 => exact Case210.exclude g h0 h2 h5 h6 h7 h8 h10 h12 h13 h14
  | res211 g h0 h2 h4 h5 h6 h7 h8 h10 h11 => exact Case211.exclude g h0 h2 h4 h5 h6 h7 h8 h10 h11
  | res212 g h0 h2 h4 h5 h6 h7 h8 h10 h14 => exact Case212.exclude g h0 h2 h4 h5 h6 h7 h8 h10 h14
  | res213 g h0 h2 h4 h5 h6 h7 h8 h10 h11 h13 => exact Case213.exclude g h0 h2 h4 h5 h6 h7 h8 h10 h11 h13
  | res214 g h0 h2 h4 h5 h6 h7 h8 h10 h11 h13 => exact Case214.exclude g h0 h2 h4 h5 h6 h7 h8 h10 h11 h13
  | res215 g h2 h4 h5 h6 h7 h8 h10 h11 h14 => exact Case215.exclude g h2 h4 h5 h6 h7 h8 h10 h11 h14
  | res216 g h2 h4 h5 h6 h7 h8 h10 h11 h14 => exact Case216.exclude g h2 h4 h5 h6 h7 h8 h10 h11 h14
  | res217 g h0 h2 h4 h5 h6 h7 h8 h10 h11 h13 => exact Case217.exclude g h0 h2 h4 h5 h6 h7 h8 h10 h11 h13
  | res218 g h0 h2 h4 h5 h6 h7 h8 h10 h11 => exact Case218.exclude g h0 h2 h4 h5 h6 h7 h8 h10 h11
  | res219 g h0 h2 h4 h5 h6 h7 h8 h10 h14 => exact Case219.exclude g h0 h2 h4 h5 h6 h7 h8 h10 h14
  | res220 g h0 h2 h4 h5 h7 h8 h10 h11 h14 => exact Case220.exclude g h0 h2 h4 h5 h7 h8 h10 h11 h14
  | res221 g h0 h2 h4 h5 h6 h7 h8 h12 h14 => exact Case221.exclude g h0 h2 h4 h5 h6 h7 h8 h12 h14
  | res222 g h0 h2 h4 h5 h6 h7 h8 h12 h14 => exact Case222.exclude g h0 h2 h4 h5 h6 h7 h8 h12 h14
  | res223 g h0 h4 h5 h6 h7 h8 h9 h10 h12 h14 => exact Case223.exclude g h0 h4 h5 h6 h7 h8 h9 h10 h12 h14
  | res224 g h0 h2 h4 h5 h6 h7 h8 h10 h14 => exact Case224.exclude g h0 h2 h4 h5 h6 h7 h8 h10 h14
  | res225 g h0 h4 h5 h6 h7 h8 h9 h10 h12 h14 => exact Case225.exclude g h0 h4 h5 h6 h7 h8 h9 h10 h12 h14
  | res226 g h0 h4 h5 h6 h7 h8 h9 h10 h12 h14 => exact Case226.exclude g h0 h4 h5 h6 h7 h8 h9 h10 h12 h14
  | res227 g h0 h4 h5 h6 h7 h8 h9 h10 h12 h14 => exact Case227.exclude g h0 h4 h5 h6 h7 h8 h9 h10 h12 h14
  | res228 g h0 h4 h5 h6 h7 h8 h9 h10 h12 h14 => exact Case228.exclude g h0 h4 h5 h6 h7 h8 h9 h10 h12 h14
  | res229 g h0 h4 h5 h6 h7 h8 h9 h10 h12 h14 => exact Case229.exclude g h0 h4 h5 h6 h7 h8 h9 h10 h12 h14
  | res230 g h0 h2 h4 h5 h6 h7 h8 h10 h11 h13 => exact Case230.exclude g h0 h2 h4 h5 h6 h7 h8 h10 h11 h13
  | res231 g h0 h2 h5 h6 h7 h8 h10 h11 h12 h13 => exact Case231.exclude g h0 h2 h5 h6 h7 h8 h10 h11 h12 h13
  | res232 g h0 h2 h5 h6 h7 h8 h10 h11 h12 h13 => exact Case232.exclude g h0 h2 h5 h6 h7 h8 h10 h11 h12 h13
  | res233 g h0 h2 h5 h6 h7 h8 h10 h11 h12 h13 => exact Case233.exclude g h0 h2 h5 h6 h7 h8 h10 h11 h12 h13
  | res234 g h0 h2 h4 h5 h6 h7 h8 h10 h11 h13 => exact Case234.exclude g h0 h2 h4 h5 h6 h7 h8 h10 h11 h13
  | res235 g h0 h2 h4 h5 h6 h7 h8 h10 h11 => exact Case235.exclude g h0 h2 h4 h5 h6 h7 h8 h10 h11
  | res236 g h0 h2 h4 h5 h6 h7 h8 h10 h11 h13 => exact Case236.exclude g h0 h2 h4 h5 h6 h7 h8 h10 h11 h13
  | res237 g h0 h2 h4 h5 h6 h7 h8 h10 h11 => exact Case237.exclude g h0 h2 h4 h5 h6 h7 h8 h10 h11
  | res238 g h0 h2 h4 h5 h7 h8 h10 h11 h14 => exact Case238.exclude g h0 h2 h4 h5 h7 h8 h10 h11 h14
  | res239 g h0 h2 h4 h5 h7 h8 h10 h11 h14 => exact Case239.exclude g h0 h2 h4 h5 h7 h8 h10 h11 h14
  | res240 g h0 h2 h4 h5 h8 h10 h11 h12 h14 => exact Case240.exclude g h0 h2 h4 h5 h8 h10 h11 h12 h14
  | res241 g h0 h2 h4 h5 h6 h7 h8 h12 h14 => exact Case241.exclude g h0 h2 h4 h5 h6 h7 h8 h12 h14
  | res242 g h0 h2 h4 h5 h6 h7 h8 h12 h14 => exact Case242.exclude g h0 h2 h4 h5 h6 h7 h8 h12 h14
  | res243 g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13 => exact Case243.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13
  | res244 g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13 => exact Case244.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13
  | res245 g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13 => exact Case245.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13
  | res246 g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13 => exact Case246.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13
  | res247 g h0 h2 h5 h7 h8 h10 h11 h12 h13 => exact Case247.exclude g h0 h2 h5 h7 h8 h10 h11 h12 h13
  | res248 g h0 h2 h5 h7 h8 h10 h11 h12 h13 => exact Case248.exclude g h0 h2 h5 h7 h8 h10 h11 h12 h13
  | res249 g h0 h2 h5 h7 h8 h10 h11 h12 h13 => exact Case249.exclude g h0 h2 h5 h7 h8 h10 h11 h12 h13
  | res250 g h0 h2 h4 h5 h6 h7 h8 h10 h11 => exact Case250.exclude g h0 h2 h4 h5 h6 h7 h8 h10 h11
  | res251 g h0 h2 h4 h5 h6 h7 h8 h10 h11 h13 => exact Case251.exclude g h0 h2 h4 h5 h6 h7 h8 h10 h11 h13
  | res252 g h0 h2 h4 h5 h6 h7 h8 h10 h11 => exact Case252.exclude g h0 h2 h4 h5 h6 h7 h8 h10 h11
  | res253 g h0 h2 h4 h5 h8 h10 h11 h12 h14 => exact Case253.exclude g h0 h2 h4 h5 h8 h10 h11 h12 h14
  | res254 g h0 h2 h4 h5 h8 h9 h10 h11 h12 h14 => exact Case254.exclude g h0 h2 h4 h5 h8 h9 h10 h11 h12 h14
  | res255 g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13 => exact Case255.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13
  | res256 g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13 => exact Case256.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13
  | res257 g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13 => exact Case257.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13
  | res258 g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13 => exact Case258.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13
  | res259 g h0 h2 h4 h5 h8 h9 h10 h11 h12 h14 => exact Case259.exclude g h0 h2 h4 h5 h8 h9 h10 h11 h12 h14
  | res260 g h0 h2 h4 h5 h9 h10 h11 h13 h14 => exact Case260.exclude g h0 h2 h4 h5 h9 h10 h11 h13 h14
  | res261 g h0 h2 h4 h5 h9 h10 h11 h13 h14 => exact Case261.exclude g h0 h2 h4 h5 h9 h10 h11 h13 h14
  | res262 g h0 h2 h4 h5 h7 h9 h10 h11 h14 => exact Case262.exclude g h0 h2 h4 h5 h7 h9 h10 h11 h14
  | res263 g h0 h2 h4 h5 h7 h9 h10 h11 h14 => exact Case263.exclude g h0 h2 h4 h5 h7 h9 h10 h11 h14
  | res264 g h0 h2 h4 h5 h7 h9 h10 h11 h14 => exact Case264.exclude g h0 h2 h4 h5 h7 h9 h10 h11 h14
  | res265 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case265.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res266 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case266.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res267 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case267.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res268 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case268.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res269 g h0 h2 h5 h8 h9 h10 h11 h12 h14 => exact Case269.exclude g h0 h2 h5 h8 h9 h10 h11 h12 h14
  | res270 g h0 h2 h5 h8 h9 h10 h11 h12 h14 => exact Case270.exclude g h0 h2 h5 h8 h9 h10 h11 h12 h14
  | res271 g h0 h2 h5 h6 h7 h8 h9 h10 h14 => exact Case271.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h14
  | res272 g h0 h2 h5 h7 h8 h9 h10 h11 h14 => exact Case272.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h14
  | res273 g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 => exact Case273.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12
  | res274 g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 => exact Case274.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12
  | res275 g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 => exact Case275.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12
  | res276 g h0 h2 h5 h6 h9 h10 h11 h12 h13 h14 => exact Case276.exclude g h0 h2 h5 h6 h9 h10 h11 h12 h13 h14
  | res277 g h0 h2 h5 h6 h9 h10 h11 h12 h13 h14 => exact Case277.exclude g h0 h2 h5 h6 h9 h10 h11 h12 h13 h14
  | res278 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case278.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res279 g h0 h2 h5 h6 h9 h10 h11 h12 h13 h14 => exact Case279.exclude g h0 h2 h5 h6 h9 h10 h11 h12 h13 h14
  | res280 g h0 h2 h5 h8 h9 h10 h11 h14 => exact Case280.exclude g h0 h2 h5 h8 h9 h10 h11 h14
  | res281 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case281.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res282 g h0 h2 h5 h7 h8 h9 h10 h11 h14 => exact Case282.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h14
  | res283 g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 => exact Case283.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12
  | res284 g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 => exact Case284.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12
  | res285 g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 => exact Case285.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12
  | res286 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case286.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res287 g h0 h2 h5 h7 h8 h9 h10 h11 h14 => exact Case287.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h14
  | res288 g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 => exact Case288.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12
  | res289 g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 => exact Case289.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12
  | res290 g h0 h2 h4 h5 h7 h9 h10 h11 h14 => exact Case290.exclude g h0 h2 h4 h5 h7 h9 h10 h11 h14
  | res291 g h0 h2 h5 h6 h9 h10 h11 h12 h13 h14 => exact Case291.exclude g h0 h2 h5 h6 h9 h10 h11 h12 h13 h14
  | res292 g h0 h2 h4 h5 h7 h9 h10 h11 h14 => exact Case292.exclude g h0 h2 h4 h5 h7 h9 h10 h11 h14
  | res293 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case293.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res294 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case294.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res295 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case295.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res296 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case296.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res297 g h0 h2 h4 h5 h6 h7 h9 h11 h12 h13 => exact Case297.exclude g h0 h2 h4 h5 h6 h7 h9 h11 h12 h13
  | res298 g h0 h2 h5 h6 h9 h10 h11 h12 h13 h14 => exact Case298.exclude g h0 h2 h5 h6 h9 h10 h11 h12 h13 h14
  | res299 g h0 h2 h4 h5 h7 h9 h10 h11 h14 => exact Case299.exclude g h0 h2 h4 h5 h7 h9 h10 h11 h14
  | res300 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case300.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res301 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case301.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res302 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case302.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res303 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case303.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res304 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case304.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res305 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case305.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res306 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case306.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res307 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case307.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res308 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case308.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res309 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case309.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res310 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case310.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res311 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case311.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res312 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case312.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res313 g h0 h2 h4 h5 h6 h7 h10 h11 h12 => exact Case313.exclude g h0 h2 h4 h5 h6 h7 h10 h11 h12
  | res314 g h0 h2 h4 h5 h7 h8 h10 h11 h14 => exact Case314.exclude g h0 h2 h4 h5 h7 h8 h10 h11 h14
  | res315 g h0 h2 h4 h5 h6 h7 h11 h12 h14 => exact Case315.exclude g h0 h2 h4 h5 h6 h7 h11 h12 h14
  | res316 g h0 h2 h4 h5 h6 h7 h11 h12 h14 => exact Case316.exclude g h0 h2 h4 h5 h6 h7 h11 h12 h14
  | res317 g h0 h2 h4 h5 h6 h7 h8 h12 h14 => exact Case317.exclude g h0 h2 h4 h5 h6 h7 h8 h12 h14
  | res318 g h0 h4 h5 h6 h8 h10 h11 h12 h13 h14 => exact Case318.exclude g h0 h4 h5 h6 h8 h10 h11 h12 h13 h14
  | res319 g h0 h4 h5 h6 h8 h10 h11 h12 h13 h14 => exact Case319.exclude g h0 h4 h5 h6 h8 h10 h11 h12 h13 h14
  | res320 g h0 h2 h4 h5 h6 h7 h11 h12 h14 => exact Case320.exclude g h0 h2 h4 h5 h6 h7 h11 h12 h14
  | res321 g h0 h2 h4 h5 h6 h7 h8 h12 h14 => exact Case321.exclude g h0 h2 h4 h5 h6 h7 h8 h12 h14
  | res322 g h0 h2 h4 h5 h7 h8 h10 h11 h14 => exact Case322.exclude g h0 h2 h4 h5 h7 h8 h10 h11 h14
  | res323 g h0 h2 h4 h5 h6 h7 h8 h12 h14 => exact Case323.exclude g h0 h2 h4 h5 h6 h7 h8 h12 h14
  | res324 g h0 h2 h4 h5 h6 h7 h11 h12 h14 => exact Case324.exclude g h0 h2 h4 h5 h6 h7 h11 h12 h14
  | res325 g h0 h2 h4 h5 h6 h7 h8 h12 h14 => exact Case325.exclude g h0 h2 h4 h5 h6 h7 h8 h12 h14
  | res326 g h0 h4 h5 h6 h8 h10 h11 h12 h13 h14 => exact Case326.exclude g h0 h4 h5 h6 h8 h10 h11 h12 h13 h14
  | res327 g h0 h4 h5 h6 h8 h10 h11 h12 h13 h14 => exact Case327.exclude g h0 h4 h5 h6 h8 h10 h11 h12 h13 h14
  | res328 g h0 h4 h5 h6 h8 h10 h11 h12 h13 h14 => exact Case328.exclude g h0 h4 h5 h6 h8 h10 h11 h12 h13 h14
  | res329 g h0 h4 h5 h6 h8 h10 h11 h12 h13 h14 => exact Case329.exclude g h0 h4 h5 h6 h8 h10 h11 h12 h13 h14
  | res330 g h0 h2 h4 h5 h6 h7 h8 h12 h14 => exact Case330.exclude g h0 h2 h4 h5 h6 h7 h8 h12 h14
  | res331 g h0 h2 h4 h5 h6 h7 h11 h12 h13 h14 => exact Case331.exclude g h0 h2 h4 h5 h6 h7 h11 h12 h13 h14
  | res332 g h0 h2 h4 h5 h6 h7 h11 h12 h13 h14 => exact Case332.exclude g h0 h2 h4 h5 h6 h7 h11 h12 h13 h14
  | res333 g h0 h2 h4 h5 h7 h9 h10 h11 h14 => exact Case333.exclude g h0 h2 h4 h5 h7 h9 h10 h11 h14
  | res334 g h0 h2 h4 h5 h7 h9 h10 h11 h14 => exact Case334.exclude g h0 h2 h4 h5 h7 h9 h10 h11 h14
  | res335 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case335.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res336 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case336.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res337 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case337.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res338 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case338.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res339 g h0 h2 h5 h6 h7 h8 h9 h11 h12 => exact Case339.exclude g h0 h2 h5 h6 h7 h8 h9 h11 h12
  | res340 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case340.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res341 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case341.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res342 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case342.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res343 g h0 h5 h6 h7 h8 h9 h10 h11 h12 h14 => exact Case343.exclude g h0 h5 h6 h7 h8 h9 h10 h11 h12 h14
  | res344 g h0 h2 h5 h6 h7 h8 h9 h11 h12 => exact Case344.exclude g h0 h2 h5 h6 h7 h8 h9 h11 h12
  | res345 g h0 h2 h4 h5 h6 h7 h9 h13 h14 => exact Case345.exclude g h0 h2 h4 h5 h6 h7 h9 h13 h14
  | res346 g h0 h2 h4 h5 h7 h9 h10 h11 h14 => exact Case346.exclude g h0 h2 h4 h5 h7 h9 h10 h11 h14
  | res347 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case347.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res348 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case348.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res349 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case349.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res350 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case350.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res351 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case351.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res352 g h0 h2 h5 h6 h7 h8 h9 h10 h11 => exact Case352.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11
  | res353 g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 => exact Case353.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12
  | res354 g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 => exact Case354.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12
  | res355 g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 => exact Case355.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12
  | res356 g h0 h2 h5 h6 h7 h8 h9 h11 h12 => exact Case356.exclude g h0 h2 h5 h6 h7 h8 h9 h11 h12
  | res357 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case357.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res358 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case358.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res359 g h0 h2 h5 h6 h7 h8 h9 h10 h11 => exact Case359.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11
  | res360 g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 => exact Case360.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12
  | res361 g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 => exact Case361.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12
  | res362 g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 => exact Case362.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h11 h12
  | res363 g h0 h2 h5 h6 h7 h8 h9 h11 h12 => exact Case363.exclude g h0 h2 h5 h6 h7 h8 h9 h11 h12
  | res364 g h0 h2 h4 h5 h6 h7 h8 h10 h11 h13 => exact Case364.exclude g h0 h2 h4 h5 h6 h7 h8 h10 h11 h13
  | res365 g h0 h2 h4 h5 h9 h10 h11 h13 h14 => exact Case365.exclude g h0 h2 h4 h5 h9 h10 h11 h13 h14
  | res366 g h0 h2 h4 h5 h9 h10 h11 h13 h14 => exact Case366.exclude g h0 h2 h4 h5 h9 h10 h11 h13 h14
  | res367 g h0 h2 h4 h5 h9 h10 h11 h13 h14 => exact Case367.exclude g h0 h2 h4 h5 h9 h10 h11 h13 h14
  | res368 g h0 h2 h4 h5 h9 h10 h11 h13 h14 => exact Case368.exclude g h0 h2 h4 h5 h9 h10 h11 h13 h14
  | res369 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case369.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res370 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case370.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res371 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case371.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res372 g h0 h2 h4 h5 h6 h7 h9 h11 h12 h13 => exact Case372.exclude g h0 h2 h4 h5 h6 h7 h9 h11 h12 h13
  | res373 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case373.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res374 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case374.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res375 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case375.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res376 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case376.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res377 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case377.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res378 g h0 h2 h4 h5 h6 h8 h10 h11 h12 h14 => exact Case378.exclude g h0 h2 h4 h5 h6 h8 h10 h11 h12 h14
  | res379 g h0 h2 h4 h5 h6 h8 h10 h11 h12 h14 => exact Case379.exclude g h0 h2 h4 h5 h6 h8 h10 h11 h12 h14
  | res380 g h0 h2 h4 h5 h6 h7 h11 h12 h13 h14 => exact Case380.exclude g h0 h2 h4 h5 h6 h7 h11 h12 h13 h14
  | res381 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case381.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res382 g h0 h3 h4 h7 h8 h9 h11 h12 h14 => exact Case382.exclude g h0 h3 h4 h7 h8 h9 h11 h12 h14
  | res383 g h0 h3 h4 h5 h7 h8 h9 h11 h12 h14 => exact Case383.exclude g h0 h3 h4 h5 h7 h8 h9 h11 h12 h14
  | res384 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case384.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res385 g h2 h5 h6 h7 h9 h10 h11 => exact Case385.exclude g h2 h5 h6 h7 h9 h10 h11
  | res386 g h0 h2 h4 h5 h6 h7 h8 h10 h11 h13 => exact Case386.exclude g h0 h2 h4 h5 h6 h7 h8 h10 h11 h13
  | res387 g h0 h2 h4 h5 h6 h7 h8 h10 h11 h13 => exact Case387.exclude g h0 h2 h4 h5 h6 h7 h8 h10 h11 h13
  | res388 g h0 h2 h4 h5 h9 h10 h11 h13 h14 => exact Case388.exclude g h0 h2 h4 h5 h9 h10 h11 h13 h14
  | res389 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case389.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res390 g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12 => exact Case390.exclude g h0 h2 h4 h5 h6 h7 h9 h10 h11 h12
  | res391 g h0 h4 h5 h6 h7 h8 h9 h11 h12 h13 => exact Case391.exclude g h0 h4 h5 h6 h7 h8 h9 h11 h12 h13
  | res392 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case392.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res393 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case393.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res394 g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14 => exact Case394.exclude g h0 h2 h5 h6 h7 h8 h9 h10 h13 h14
  | res395 g h2 h5 h6 h8 h9 h10 h11 h14 => exact Case395.exclude g h2 h5 h6 h8 h9 h10 h11 h14
  | res396 g h0 h2 h5 h9 h10 h14 => exact Case396.exclude g h0 h2 h5 h9 h10 h14
  | unk0 g h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 => exact Case397.exclude g h0 h2 h5 h7 h8 h9 h10 h11 h12 h13

theorem lowerSeven {k : Nat} (h : Attainable k) : 7≤k := by
  have := Five.lowerSix h
  by_cases t : k=6
  · subst k;exact False.elim (noSix h)
  omega
#print axioms noSix
#print axioms lowerSeven
end SixTiles
