import Plus.Gate66RunP30011
import Plus.Gate66Ends
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private theorem escapeP30011k10i0 : ¬gets 10 P3 ⟨false,false,true,true⟩ ⟨1,3,3,2,1⟩ := by
  apply exceptional (r:=[(4,5),(2,5)]) (c:=⟨6,18874368000,[⟨5,[-4],0,0⟩,⟨5,[-2],0,0⟩,⟨109375,[-8649,-78120,410040,3088500,-3813600,-19131000,23817750,15695000,-26907500,4687500,3400000,-1250000],11,6⟩]⟩) (projectP30011 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact height2 p good q
  · exact height3 p good q

theorem lastP30011k10 (m : w∈exP30011k10) : ¬gets 10 P3 ⟨false,false,true,true⟩ w := by
  simp only [exP30011k10,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl
  exact escapeP30011k10i0

private theorem escapeP30011k13i0 : ¬gets 13 P3 ⟨false,false,true,true⟩ ⟨2,4,4,2,1⟩ := by
  apply exceptional (r:=[(1,1),(1,5)]) (c:=⟨6,4211490816,[⟨1,[-1],0,0⟩,⟨5,[-1],0,0⟩,⟨33787663,[-17040384,-95307264,415364352,1882933104,-2754802921,-7378826624,9658864436,4897868768,-8923313230,1615867136,1041105572,-386144720],11,7⟩]⟩) (projectP30011 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact height4 p good q
  · exact height5 p good q

theorem lastP30011k13 (m : w∈exP30011k13) : ¬gets 13 P3 ⟨false,false,true,true⟩ w := by
  simp only [exP30011k13,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl
  exact escapeP30011k13i0

private theorem escapeP30011k17i0 : ¬gets 17 P3 ⟨false,false,true,true⟩ ⟨2,4,6,4,1⟩ := by
  apply exceptional (r:=[(1,1),(1,5)]) (c:=⟨6,12315672576,[⟨1,[-1],0,0⟩,⟨5,[-1],0,0⟩,⟨168962983,[-25887744,-220045824,696021888,6047151600,-5869659649,-32763185536,34909832452,30294737120,-43806263374,7269667840,5298906324,-1931005520],23,20⟩]⟩) (projectP30011 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact height6 p good q
  · exact height7 p good q

private theorem escapeP30011k17i1 : ¬gets 17 P3 ⟨false,false,true,true⟩ ⟨2,4,7,3,1⟩ := by
  apply exceptional (r:=[(1,1),(1,5)]) (c:=⟨6,12315672576,[⟨1,[-1],0,0⟩,⟨5,[-1],0,0⟩,⟨168962983,[-28901376,-258822144,575394240,6480374160,-3397988305,-34708733536,29204503116,36524735552,-44879341182,6860749024,5401136028,-1931005520],19,7⟩]⟩) (projectP30011 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact height8 p good q
  · exact height9 p good q

private theorem escapeP30011k17i2 : ¬gets 17 P3 ⟨false,false,true,true⟩ ⟨2,4,8,2,1⟩ := by
  apply exceptional (r:=[(1,1),(1,5)]) (c:=⟨6,12315672576,[⟨1,[-1],0,0⟩,⟨5,[-1],0,0⟩,⟨168962983,[-32080896,-300418560,430169088,6840019632,-862436401,-36118489408,22790601268,42979238432,-45935046622,6451830208,5503365732,-1931005520],5,2⟩]⟩) (projectP30011 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact height10 p good q
  · exact height11 p good q

theorem lastP30011k17 (m : w∈exP30011k17) : ¬gets 17 P3 ⟨false,false,true,true⟩ w := by
  simp only [exP30011k17,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact escapeP30011k17i0
  · exact escapeP30011k17i1
  · exact escapeP30011k17i2

end Gate66
