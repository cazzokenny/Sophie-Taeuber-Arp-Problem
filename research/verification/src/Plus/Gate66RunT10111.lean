import Plus.Gate66Slices
import Plus.Gate66CaseT10111
import Plus.Gate66MapT10111
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
variable {k : Nat} {s a b c d : Int} {w : Five}

def exT10111k10 : List Five := []

private def wsT10111k10b0 : List Five :=
  []
private def certT10111k10b0 : List Cert :=
  []

private theorem doneT10111k10b0 : Sift 10 T1 ⟨false,true,true,true⟩ exT10111k10 wsT10111k10b0 :=
  stripValid (projectT10111 10) (cs:=certT10111k10b0) (by decide +kernel)

private theorem partitionT10111k10 : passT10111 10 = wsT10111k10b0 := by
  decide +kernel

theorem sweepT10111k10 (m : w∈orders 10) (g : gets 10 T1 ⟨false,true,true,true⟩ w) :
    w∈exT10111k10 :=
  together (fun h => wallsT10111 h) doneT10111k10b0 partitionT10111k10 m g

def exT10111k11 : List Five := []

private def wsT10111k11b0 : List Five :=
  []
private def certT10111k11b0 : List Cert :=
  []

private theorem doneT10111k11b0 : Sift 11 T1 ⟨false,true,true,true⟩ exT10111k11 wsT10111k11b0 :=
  stripValid (projectT10111 11) (cs:=certT10111k11b0) (by decide +kernel)

private theorem partitionT10111k11 : passT10111 11 = wsT10111k11b0 := by
  decide +kernel

theorem sweepT10111k11 (m : w∈orders 11) (g : gets 11 T1 ⟨false,true,true,true⟩ w) :
    w∈exT10111k11 :=
  together (fun h => wallsT10111 h) doneT10111k11b0 partitionT10111k11 m g

def exT10111k13 : List Five := []

private def wsT10111k13b0 : List Five :=
  [⟨1,1,1,3,7⟩]
private def certT10111k13b0 : List Cert :=
  [⟨6,863895552,[⟨104,[3],0,0⟩,⟨4455516,[-34992,-1213056,-6312384,71134128,346132956,-414758448,-1510112344,749669128,231029929,-75001186],7,4⟩]⟩]

private theorem doneT10111k13b0 : Sift 13 T1 ⟨false,true,true,true⟩ exT10111k13 wsT10111k13b0 :=
  stripValid (projectT10111 13) (cs:=certT10111k13b0) (by decide +kernel)

private theorem partitionT10111k13 : passT10111 13 = wsT10111k13b0 := by
  decide +kernel

theorem sweepT10111k13 (m : w∈orders 13) (g : gets 13 T1 ⟨false,true,true,true⟩ w) :
    w∈exT10111k13 :=
  together (fun h => wallsT10111 h) doneT10111k13b0 partitionT10111k13 m g

def exT10111k17 : List Five := []

private def wsT10111k17b0 : List Five :=
  [⟨1,1,1,3,11⟩,⟨1,1,1,4,10⟩,⟨1,1,2,3,10⟩,⟨1,1,1,5,9⟩,⟨1,1,2,4,9⟩,⟨1,2,1,4,9⟩,⟨1,2,2,3,9⟩,⟨1,2,1,5,8⟩,⟨1,2,2,4,8⟩]
private def certT10111k17b0 : List Cert :=
  [⟨6,1931870208,[⟨136,[3],0,0⟩,⟨17038284,[-34992,-1586304,-12279168,124306992,959293884,-408682992,-5492065832,2189586536,957568265,-286811114],5,4⟩]⟩,
   ⟨6,1931870208,[⟨136,[3],0,0⟩,⟨19877998,[-34992,-1586304,-11441952,146280240,948307260,-1268968944,-5904757832,3193174872,1020376057,-332246538],11,7⟩]⟩,
   ⟨6,3863740416,[⟨136,[3],0,0⟩,⟨9938999,[-31104,-1410048,-10050264,127802736,883845810,45926724,-4118931462,1545639626,532529896,-167543126],19,5⟩]⟩,
   ⟨6,1931870208,[⟨136,[3],0,0⟩,⟨22717712,[-34992,-1586304,-10604736,168253488,926334012,-2219811312,-6038234216,4325051464,1067147817,-377681962],5,3⟩]⟩,
   ⟨6,7727480832,[⟨136,[3],0,0⟩,⟨5679428,[-15552,-705024,-4661604,73015272,423424593,-252832806,-2172130647,1057793465,277957888,-95130419],29,3⟩]⟩,
   ⟨6,30909923328,[⟨68,[3],0,0⟩,⟨2839714,[-7776,-330480,-1542240,34562088,131829084,-350729244,-816226168,424119638,156601875,-48275138],11,5⟩]⟩,
   ⟨6,3863740416,[⟨68,[3],0,0⟩,⟨22717712,[-97200,-4186080,-20945088,423734112,1996007400,-1368722496,-9054934128,3284045720,1297999861,-389040818],11,2⟩]⟩,
   ⟨6,7727480832,[⟨68,[3],0,0⟩,⟨12778713,[-31104,-1321920,-5441904,155727072,477876528,-2085863280,-3318790456,2320547464,643779868,-215818264],5,2⟩]⟩,
   ⟨6,11591221248,[⟨68,[3],0,0⟩,⟨8519142,[-32400,-1395360,-6232608,158889888,603688632,-970337152,-3159962992,1513400520,444248199,-144825414],7,4⟩]⟩]

private theorem doneT10111k17b0 : Sift 17 T1 ⟨false,true,true,true⟩ exT10111k17 wsT10111k17b0 :=
  stripValid (projectT10111 17) (cs:=certT10111k17b0) (by decide +kernel)

private theorem partitionT10111k17 : passT10111 17 = wsT10111k17b0 := by
  decide +kernel

theorem sweepT10111k17 (m : w∈orders 17) (g : gets 17 T1 ⟨false,true,true,true⟩ w) :
    w∈exT10111k17 :=
  together (fun h => wallsT10111 h) doneT10111k17b0 partitionT10111k17 m g
#print axioms sweepT10111k17
end Gate66
