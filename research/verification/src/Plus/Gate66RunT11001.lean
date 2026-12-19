import Plus.Gate66Slices
import Plus.Gate66CaseT11001
import Plus.Gate66MapT11001
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
variable {k : Nat} {s a b c d : Int} {w : Five}

def exT11001k10 : List Five := []

private def wsT11001k10b0 : List Five :=
  []
private def certT11001k10b0 : List Cert :=
  []

private theorem doneT11001k10b0 : Sift 10 T1 ⟨true,false,false,true⟩ exT11001k10 wsT11001k10b0 :=
  stripValid (projectT11001 10) (cs:=certT11001k10b0) (by decide +kernel)

private theorem partitionT11001k10 : passT11001 10 = wsT11001k10b0 := by
  decide +kernel

theorem sweepT11001k10 (m : w∈orders 10) (g : gets 10 T1 ⟨true,false,false,true⟩ w) :
    w∈exT11001k10 :=
  together (fun h => wallsT11001 h) doneT11001k10b0 partitionT11001k10 m g

def exT11001k11 : List Five := []

private def wsT11001k11b0 : List Five :=
  []
private def certT11001k11b0 : List Cert :=
  []

private theorem doneT11001k11b0 : Sift 11 T1 ⟨true,false,false,true⟩ exT11001k11 wsT11001k11b0 :=
  stripValid (projectT11001 11) (cs:=certT11001k11b0) (by decide +kernel)

private theorem partitionT11001k11 : passT11001 11 = wsT11001k11b0 := by
  decide +kernel

theorem sweepT11001k11 (m : w∈orders 11) (g : gets 11 T1 ⟨true,false,false,true⟩ w) :
    w∈exT11001k11 :=
  together (fun h => wallsT11001 h) doneT11001k11b0 partitionT11001k11 m g

def exT11001k13 : List Five := []

private def wsT11001k13b0 : List Five :=
  [⟨1,4,4,3,1⟩,⟨1,4,5,2,1⟩]
private def certT11001k13b0 : List Cert :=
  [⟨6,1871773696,[⟨1,[-2],0,0⟩,⟨973778,[172800,1388160,-1482624,-6971679,-1603134],7,1⟩]⟩,
   ⟨6,1871773696,[⟨1,[-2],0,0⟩,⟨1041716,[148608,1339560,428220,-5465655,-2124330],7,2⟩]⟩]

private theorem doneT11001k13b0 : Sift 13 T1 ⟨true,false,false,true⟩ exT11001k13 wsT11001k13b0 :=
  stripValid (projectT11001 13) (cs:=certT11001k13b0) (by decide +kernel)

private theorem partitionT11001k13 : passT11001 13 = wsT11001k13b0 := by
  decide +kernel

theorem sweepT11001k13 (m : w∈orders 13) (g : gets 13 T1 ⟨true,false,false,true⟩ w) :
    w∈exT11001k13 :=
  together (fun h => wallsT11001 h) doneT11001k13b0 partitionT11001k13 m g

def exT11001k17 : List Five := []

private def wsT11001k17b0 : List Five :=
  [⟨1,5,5,4,2⟩,⟨1,5,6,3,2⟩,⟨1,6,5,3,2⟩,⟨1,5,7,2,2⟩,⟨1,6,6,2,2⟩,⟨1,4,6,5,1⟩,⟨1,5,5,5,1⟩,⟨1,4,7,4,1⟩,⟨1,5,6,4,1⟩,⟨1,6,5,4,1⟩,⟨1,4,8,3,1⟩,⟨1,5,7,3,1⟩,⟨1,6,6,3,1⟩,⟨1,5,8,2,1⟩,⟨1,6,7,2,1⟩]
private def certT11001k17b0 : List Cert :=
  [⟨6,5473632256,[⟨1,[-2],0,0⟩,⟨2880752,[302400,3244320,-3282768,-20523471,-4374882],13,10⟩]⟩,
   ⟨6,5473632256,[⟨1,[-2],0,0⟩,⟨3035078,[274752,3209544,1034892,-17243151,-5522790],7,2⟩]⟩,
   ⟨6,5473632256,[⟨1,[-2],0,0⟩,⟨2830466,[274752,2922264,-1525716,-17595357,-4066230],5,1⟩]⟩,
   ⟨6,5473632256,[⟨1,[-2],0,0⟩,⟨3189404,[241920,3086640,4632840,-13618887,-6712314],11,5⟩]⟩,
   ⟨6,5473632256,[⟨1,[-2],0,0⟩,⟨2974388,[241920,2842128,2446776,-14214669,-5193330],11,10⟩]⟩,
   ⟨6,5473632256,[⟨1,[-2],0,0⟩,⟨2910230,[302400,3320496,-4395384,-20760111,-6119286],13,6⟩]⟩,
   ⟨6,5473632256,[⟨1,[-2],0,0⟩,⟨2726426,[302400,2990448,-7548408,-21579885,-4621110],37,16⟩]⟩,
   ⟨6,5473632256,[⟨1,[-2],0,0⟩,⟨3074960,[274752,3229560,-354348,-17429607,-7329618],31,4⟩]⟩,
   ⟨6,5473632256,[⟨1,[-2],0,0⟩,⟨2880752,[274752,2942280,-3074076,-18456237,-5769018],5,3⟩]⟩,
   ⟨6,5473632256,[⟨1,[-2],0,0⟩,⟨2686544,[274752,2655000,-5661612,-19036107,-4333266],11,4⟩]⟩,
   ⟨6,5473632256,[⟨1,[-2],0,0⟩,⟨3239690,[241920,3050496,3025728,-13740471,-8581566],31,8⟩]⟩,
   ⟨6,5473632256,[⟨1,[-2],0,0⟩,⟨3035078,[241920,2805984,709920,-14981301,-6958542],13,2⟩]⟩,
   ⟨6,5473632256,[⟨1,[-2],0,0⟩,⟨2830466,[241920,2561472,-1488384,-15790059,-5460366],11,1⟩]⟩,
   ⟨6,5473632256,[⟨1,[-2],0,0⟩,⟨3189404,[203904,2581560,3759516,-11155077,-8189682],7,1⟩]⟩,
   ⟨6,5473632256,[⟨1,[-2],0,0⟩,⟨2974388,[203904,2379816,1921068,-12200067,-6629082],5,2⟩]⟩]

private theorem doneT11001k17b0 : Sift 17 T1 ⟨true,false,false,true⟩ exT11001k17 wsT11001k17b0 :=
  stripValid (projectT11001 17) (cs:=certT11001k17b0) (by decide +kernel)

private theorem partitionT11001k17 : passT11001 17 = wsT11001k17b0 := by
  decide +kernel

theorem sweepT11001k17 (m : w∈orders 17) (g : gets 17 T1 ⟨true,false,false,true⟩ w) :
    w∈exT11001k17 :=
  together (fun h => wallsT11001 h) doneT11001k17b0 partitionT11001k17 m g
#print axioms sweepT11001k17
end Gate66
