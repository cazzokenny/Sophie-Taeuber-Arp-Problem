import Plus.Gate66Slices
import Plus.Gate66CaseT20011
import Plus.Gate66MapT20011
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
variable {k : Nat} {s a b c d : Int} {w : Five}

def exT20011k10 : List Five := []

private def wsT20011k10b0 : List Five :=
  []
private def certT20011k10b0 : List Cert :=
  []

private theorem doneT20011k10b0 : Sift 10 T2 ⟨false,false,true,true⟩ exT20011k10 wsT20011k10b0 :=
  stripValid (projectT20011 10) (cs:=certT20011k10b0) (by decide +kernel)

private theorem partitionT20011k10 : passT20011 10 = wsT20011k10b0 := by
  decide +kernel

theorem sweepT20011k10 (m : w∈orders 10) (g : gets 10 T2 ⟨false,false,true,true⟩ w) :
    w∈exT20011k10 :=
  together (fun h => wallsT20011 h) doneT20011k10b0 partitionT20011k10 m g

def exT20011k11 : List Five := []

private def wsT20011k11b0 : List Five :=
  []
private def certT20011k11b0 : List Cert :=
  []

private theorem doneT20011k11b0 : Sift 11 T2 ⟨false,false,true,true⟩ exT20011k11 wsT20011k11b0 :=
  stripValid (projectT20011 11) (cs:=certT20011k11b0) (by decide +kernel)

private theorem partitionT20011k11 : passT20011 11 = wsT20011k11b0 := by
  decide +kernel

theorem sweepT20011k11 (m : w∈orders 11) (g : gets 11 T2 ⟨false,false,true,true⟩ w) :
    w∈exT20011k11 :=
  together (fun h => wallsT20011 h) doneT20011k11b0 partitionT20011k11 m g

def exT20011k13 : List Five := []

private def wsT20011k13b0 : List Five :=
  []
private def certT20011k13b0 : List Cert :=
  []

private theorem doneT20011k13b0 : Sift 13 T2 ⟨false,false,true,true⟩ exT20011k13 wsT20011k13b0 :=
  stripValid (projectT20011 13) (cs:=certT20011k13b0) (by decide +kernel)

private theorem partitionT20011k13 : passT20011 13 = wsT20011k13b0 := by
  decide +kernel

theorem sweepT20011k13 (m : w∈orders 13) (g : gets 13 T2 ⟨false,false,true,true⟩ w) :
    w∈exT20011k13 :=
  together (fun h => wallsT20011 h) doneT20011k13b0 partitionT20011k13 m g

def exT20011k17 : List Five := []

private def wsT20011k17b0 : List Five :=
  [⟨1,5,5,5,1⟩,⟨1,5,6,4,1⟩,⟨1,6,5,4,1⟩,⟨1,5,7,3,1⟩,⟨1,6,6,3,1⟩,⟨1,5,8,2,1⟩,⟨1,6,7,2,1⟩]
private def certT20011k17b0 : List Cert :=
  [⟨6,80494592,[⟨276326889912,[-453600000,-5926608000,56208075120,458777010456,-2228818131963,-2071932124590,16860328659753,-15879655631700,-4437671848568,9507294318864,-1241494563660,-1287787581288],19,3⟩]⟩,
   ⟨6,80494592,[⟨291968034624,[-509664960,-7178995008,49401927648,507356490888,-1775984448123,-3598603993926,16637981352837,-12368816988300,-7156865713736,9701326297056,-846734561664,-1412916738984],11,6⟩]⟩,
   ⟨6,80494592,[⟨51,[41,-102],7,4⟩,⟨5724863424,[-14561856,-219526848,1160190432,16702852104,-17331443577,-131333864004,111618682824,82246803624,-56905195888,-14414388264],5,4⟩]⟩,
   ⟨6,80494592,[⟨307609179336,[-568995840,-8532905472,40848025680,546433040952,-1311586468587,-4904103136734,15807821504145,-8291649838788,-10082894324144,9904558948608,-443693953644,-1538045896680],11,7⟩]⟩,
   ⟨6,80494592,[⟨51,[41,-102],7,4⟩,⟨6031552536,[-16257024,-261563904,820919664,17127959544,-1750787721,-130439265660,79565425788,94977408528,-52628586604,-16254522936],5,1⟩]⟩,
   ⟨6,80494592,[⟨323250324048,[-631592640,-9988339392,30490848576,575224612776,-841134484683,-5957943169590,14332320553965,-3629969322876,-13219004976272,10116992273520,-32372739600,-1663175054376],11,4⟩]⟩,
   ⟨6,80494592,[⟨323250324048,[-739865664,-10737074880,47588914368,641722652712,-1202294794689,-5534922314214,15189335862909,-6444683817156,-10755068659472,9692330083104,-352147253712,-1569328186104],7,1⟩]⟩]

private theorem doneT20011k17b0 : Sift 17 T2 ⟨false,false,true,true⟩ exT20011k17 wsT20011k17b0 :=
  stripValid (projectT20011 17) (cs:=certT20011k17b0) (by decide +kernel)

private theorem partitionT20011k17 : passT20011 17 = wsT20011k17b0 := by
  decide +kernel

theorem sweepT20011k17 (m : w∈orders 17) (g : gets 17 T2 ⟨false,false,true,true⟩ w) :
    w∈exT20011k17 :=
  together (fun h => wallsT20011 h) doneT20011k17b0 partitionT20011k17 m g
#print axioms sweepT20011k17
end Gate66
