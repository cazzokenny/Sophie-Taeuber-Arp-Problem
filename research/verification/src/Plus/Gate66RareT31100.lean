import Plus.Gate66RunT31100
import Plus.Gate66Width
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private theorem escapeT31100k10i0 : ¬gets 10 T3 ⟨true,true,false,false⟩ ⟨1,1,1,3,4⟩ := by
  apply exceptional (r:=[(3,2)]) (c:=⟨6,-41943040000,[⟨2,[-3],0,0⟩,⟨5,[1],0,0⟩,⟨7296000,[-1858032,19666404,-52397400,1440785,91579600,-14146200,-27228000],13,4⟩]⟩) (projectT31100 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  exact topPositive (m:=3) (n:=2) good q (by decide) (by decide)

private theorem escapeT31100k10i1 : ¬gets 10 T3 ⟨true,true,false,false⟩ ⟨1,1,2,2,4⟩ := by
  apply exceptional (r:=[(3,2)]) (c:=⟨6,-671088640000,[⟨2,[-3],0,0⟩,⟨5,[1],0,0⟩,⟨432000,[-104868,1041534,-2182620,-1024705,4413100,-97200,-1683000],11,7⟩]⟩) (projectT31100 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  exact topPositive (m:=3) (n:=2) good q (by decide) (by decide)

private theorem escapeT31100k10i2 : ¬gets 10 T3 ⟨true,true,false,false⟩ ⟨1,1,3,1,4⟩ := by
  apply exceptional (r:=[(3,2)]) (c:=⟨6,-209715200000,[⟨2,[-3],0,0⟩,⟨5,[1],0,0⟩,⟨1305600,[-301104,2779452,-4010280,-5492651,10148240,1950840,-5311200],7,4⟩]⟩) (projectT31100 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  exact topPositive (m:=3) (n:=2) good q (by decide) (by decide)

private theorem escapeT31100k10i3 : ¬gets 10 T3 ⟨true,true,false,false⟩ ⟨2,2,1,1,4⟩ := by
  apply exceptional (r:=[(8,5)]) (c:=⟨6,-52428800000,[⟨5,[-8],0,0⟩,⟨8,[3],0,0⟩,⟨1322400,[-2450304,11595168,-11613792,-9668039,16336520,-538380,-4866000],7,4⟩]⟩) (projectT31100 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  exact topPositive (m:=8) (n:=5) good q (by decide) (by decide)

private theorem escapeT31100k10i4 : ¬gets 10 T3 ⟨true,true,false,false⟩ ⟨2,2,1,2,3⟩ := by
  apply exceptional (r:=[(8,5)]) (c:=⟨6,-52428800000,[⟨5,[-8],0,0⟩,⟨8,[3],0,0⟩,⟨1322400,[-2450304,13613472,-17760000,-7833911,20842520,-1979580,-5134800],13,1⟩]⟩) (projectT31100 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  exact topPositive (m:=8) (n:=5) good q (by decide) (by decide)

private theorem escapeT31100k10i5 : ¬gets 10 T3 ⟨true,true,false,false⟩ ⟨2,2,2,1,3⟩ := by
  apply exceptional (r:=[(8,5)]) (c:=⟨6,-167772160000,[⟨5,[-8],0,0⟩,⟨8,[3],0,0⟩,⟨391500,[-683424,3562308,-3527700,-3358315,5117050,117525,-1587000],13,8⟩]⟩) (projectT31100 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  exact topPositive (m:=8) (n:=5) good q (by decide) (by decide)

private theorem escapeT31100k10i6 : ¬gets 10 T3 ⟨true,true,false,false⟩ ⟨2,2,1,3,2⟩ := by
  apply exceptional (r:=[(8,5)]) (c:=⟨6,-52428800000,[⟨5,[-8],0,0⟩,⟨8,[3],0,0⟩,⟨1322400,[-2450304,15631776,-24915360,-4676135,25855400,-3651180,-5403600],7,4⟩]⟩) (projectT31100 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  exact topPositive (m:=8) (n:=5) good q (by decide) (by decide)

private theorem escapeT31100k10i7 : ¬gets 10 T3 ⟨true,true,false,false⟩ ⟨2,2,2,2,2⟩ := by
  apply exceptional (r:=[(8,5)]) (c:=⟨6,-167772160000,[⟨5,[-8],0,0⟩,⟨8,[3],0,0⟩,⟨391500,[-683424,4154148,-5472960,-2739160,6566800,-362775,-1662000],17,5⟩]⟩) (projectT31100 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  exact topPositive (m:=8) (n:=5) good q (by decide) (by decide)

theorem lastT31100k10 (m : w∈exT31100k10) : ¬gets 10 T3 ⟨true,true,false,false⟩ w := by
  simp only [exT31100k10,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact escapeT31100k10i0
  · exact escapeT31100k10i1
  · exact escapeT31100k10i2
  · exact escapeT31100k10i3
  · exact escapeT31100k10i4
  · exact escapeT31100k10i5
  · exact escapeT31100k10i6
  · exact escapeT31100k10i7

private theorem escapeT31100k17i0 : ¬gets 17 T3 ⟨true,true,false,false⟩ ⟨1,2,1,5,8⟩ := by
  apply exceptional (r:=[(24,17)]) (c:=⟨6,-21894529024,[⟨8,[1],0,0⟩,⟨17,[-24],0,0⟩,⟨208173636,[-10828512,176939460,-763692360,368397956,2003152636,-402791727,-710714580],5,1⟩]⟩) (projectT31100 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  exact topPositive (m:=24) (n:=17) good q (by decide) (by decide)

private theorem escapeT31100k17i1 : ¬gets 17 T3 ⟨true,true,false,false⟩ ⟨1,2,2,4,8⟩ := by
  apply exceptional (r:=[(24,17)]) (c:=⟨6,-21894529024,[⟨8,[1],0,0⟩,⟨17,[-24],0,0⟩,⟨201865344,[-10209024,159868224,-599203284,76912301,1692983386,-192773982,-708621642],5,4⟩]⟩) (projectT31100 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  exact topPositive (m:=24) (n:=17) good q (by decide) (by decide)

private theorem escapeT31100k17i2 : ¬gets 17 T3 ⟨true,true,false,false⟩ ⟨1,2,3,3,8⟩ := by
  apply exceptional (r:=[(24,17)]) (c:=⟨6,-21894529024,[⟨8,[1],0,0⟩,⟨17,[-24],0,0⟩,⟨195557052,[-9605088,143605044,-449751048,-147466636,1392084100,4847397,-705821232],7,3⟩]⟩) (projectT31100 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  exact topPositive (m:=24) (n:=17) good q (by decide) (by decide)

private theorem escapeT31100k17i3 : ¬gets 17 T3 ⟨true,true,false,false⟩ ⟨1,2,4,2,8⟩ := by
  apply exceptional (r:=[(24,17)]) (c:=⟨6,-21894529024,[⟨8,[1],0,0⟩,⟨17,[-24],0,0⟩,⟨189248760,[-9016704,128138256,-314740788,-311695459,1100454778,190259682,-702313350],19,1⟩]⟩) (projectT31100 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  exact topPositive (m:=24) (n:=17) good q (by decide) (by decide)

private theorem escapeT31100k17i4 : ¬gets 17 T3 ⟨true,true,false,false⟩ ⟨1,2,5,1,8⟩ := by
  apply exceptional (r:=[(24,17)]) (c:=⟨6,-21894529024,[⟨8,[1],0,0⟩,⟨17,[-24],0,0⟩,⟨182940468,[-8443872,113456196,-193577640,-422433340,818095420,363650145,-698097996],7,2⟩]⟩) (projectT31100 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  exact topPositive (m:=24) (n:=17) good q (by decide) (by decide)

private theorem escapeT31100k17i5 : ¬gets 17 T3 ⟨true,true,false,false⟩ ⟨1,2,1,6,7⟩ := by
  apply exceptional (r:=[(24,17)]) (c:=⟨6,-21894529024,[⟨8,[1],0,0⟩,⟨17,[-24],0,0⟩,⟨208173636,[-10828512,193125636,-930563952,664394816,2341320784,-547421199,-732174564],7,6⟩]⟩) (projectT31100 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  exact topPositive (m:=24) (n:=17) good q (by decide) (by decide)

private theorem escapeT31100k17i6 : ¬gets 17 T3 ⟨true,true,false,false⟩ ⟨1,2,2,5,7⟩ := by
  apply exceptional (r:=[(24,17)]) (c:=⟨6,-21894529024,[⟨8,[1],0,0⟩,⟨17,[-24],0,0⟩,⟨201865344,[-10209024,175525632,-752040492,310675493,2014421902,-330089442,-728666682],5,4⟩]⟩) (projectT31100 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  exact topPositive (m:=24) (n:=17) good q (by decide) (by decide)

private theorem escapeT31100k17i7 : ¬gets 17 T3 ⟨true,true,false,false⟩ ⟨1,2,3,4,7⟩ := by
  apply exceptional (r:=[(24,17)]) (c:=⟨6,-21894529024,[⟨8,[1],0,0⟩,⟨17,[-24],0,0⟩,⟨195557052,[-9605088,158733684,-589038576,29868320,1697666920,-125403747,-724451328],5,3⟩]⟩) (projectT31100 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  exact topPositive (m:=24) (n:=17) good q (by decide) (by decide)

private theorem escapeT31100k17i8 : ¬gets 17 T3 ⟨true,true,false,false⟩ ⟨1,2,4,3,7⟩ := by
  apply exceptional (r:=[(24,17)]) (c:=⟨6,-21894529024,[⟨8,[1],0,0⟩,⟨17,[-24],0,0⟩,⟨189248760,[-9016704,142738128,-440963340,-185181595,1391055838,66823158,-719528502],11,7⟩]⟩) (projectT31100 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  exact topPositive (m:=24) (n:=17) good q (by decide) (by decide)

private theorem escapeT31100k17i9 : ¬gets 17 T3 ⟨true,true,false,false⟩ ⟨1,2,5,2,7⟩ := by
  apply exceptional (r:=[(24,17)]) (c:=⟨6,-21894529024,[⟨8,[1],0,0⟩,⟨17,[-24],0,0⟩,⟨182940468,[-8443872,127527300,-307219920,-341331712,1094588656,246778545,-713898204],11,8⟩]⟩) (projectT31100 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  exact topPositive (m:=24) (n:=17) good q (by decide) (by decide)

private theorem escapeT31100k17i10 : ¬gets 17 T3 ⟨true,true,false,false⟩ ⟨1,2,1,7,6⟩ := by
  apply exceptional (r:=[(24,17)]) (c:=⟨6,-21894529024,[⟨8,[1],0,0⟩,⟨17,[-24],0,0⟩,⟨208173636,[-10828512,209311812,-1112387928,1028143748,2704042372,-703370223,-753634548],5,1⟩]⟩) (projectT31100 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  exact topPositive (m:=24) (n:=17) good q (by decide) (by decide)

private theorem escapeT31100k17i11 : ¬gets 17 T3 ⟨true,true,false,false⟩ ⟨1,2,2,6,6⟩ := by
  apply exceptional (r:=[(24,17)]) (c:=⟨6,-21894529024,[⟨8,[1],0,0⟩,⟨17,[-24],0,0⟩,⟨201865344,[-10209024,191183040,-919653828,606756197,2359914466,-478724454,-748711722],13,8⟩]⟩) (projectT31100 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  exact topPositive (m:=24) (n:=17) good q (by decide) (by decide)

private theorem escapeT31100k17i12 : ¬gets 17 T3 ⟨true,true,false,false⟩ ⟨1,2,3,5,6⟩ := by
  apply exceptional (r:=[(24,17)]) (c:=⟨6,-21894529024,[⟨8,[1],0,0⟩,⟨17,[-24],0,0⟩,⟨195557052,[-9605088,173862324,-742925976,264174356,2026804396,-266974443,-743081424],5,3⟩]⟩) (projectT31100 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  exact topPositive (m:=24) (n:=17) good q (by decide) (by decide)

private theorem escapeT31100k17i13 : ¬gets 17 T3 ⟨true,true,false,false⟩ ⟨1,2,4,4,6⟩ := by
  apply exceptional (r:=[(24,17)]) (c:=⟨6,-21894529024,[⟨8,[1],0,0⟩,⟨17,[-24],0,0⟩,⟨189248760,[-9016704,157338000,-581609508,-6954955,1704712162,-67932918,-736743654],11,7⟩]⟩) (projectT31100 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  exact topPositive (m:=24) (n:=17) good q (by decide) (by decide)

private theorem escapeT31100k17i14 : ¬gets 17 T3 ⟨true,true,false,false⟩ ⟨1,2,1,8,5⟩ := by
  apply exceptional (r:=[(24,17)]) (c:=⟨6,-21894529024,[⟨8,[1],0,0⟩,⟨17,[-24],0,0⟩,⟨208173636,[-10828512,225497988,-1309164288,1465637456,3091317400,-870638799,-775094532],5,1⟩]⟩) (projectT31100 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  exact topPositive (m:=24) (n:=17) good q (by decide) (by decide)

private theorem escapeT31100k17i15 : ¬gets 17 T3 ⟨true,true,false,false⟩ ⟨1,2,2,7,5⟩ := by
  apply exceptional (r:=[(24,17)]) (c:=⟨6,-21894529024,[⟨8,[1],0,0⟩,⟨17,[-24],0,0⟩,⟨201865344,[-10209024,206840448,-1102043292,971147117,2729461078,-638679018,-768756762],11,10⟩]⟩) (projectT31100 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  exact topPositive (m:=24) (n:=17) good q (by decide) (by decide)

private theorem escapeT31100k17i16 : ¬gets 17 T3 ⟨true,true,false,false⟩ ⟨1,2,3,6,5⟩ := by
  apply exceptional (r:=[(24,17)]) (c:=⟨6,-21894529024,[⟨8,[1],0,0⟩,⟨17,[-24],0,0⟩,⟨195557052,[-9605088,188990964,-911413248,561444176,2379496528,-419864691,-761711520],5,3⟩]⟩) (projectT31100 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  exact topPositive (m:=24) (n:=17) good q (by decide) (by decide)

private theorem escapeT31100k17i17 : ¬gets 17 T3 ⟨true,true,false,false⟩ ⟨1,2,4,5,5⟩ := by
  apply exceptional (r:=[(24,17)]) (c:=⟨6,-21894529024,[⟨8,[1],0,0⟩,⟨17,[-24],0,0⟩,⟨189248760,[-9016704,171937872,-736679292,228977165,2041423750,-214008546,-753958806],7,1⟩]⟩) (projectT31100 _ _) (by decide +kernel)
  intro x y X Y p _ _ good _ u
  obtain ⟨v,h,q⟩ := u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  exact topPositive (m:=24) (n:=17) good q (by decide) (by decide)

theorem lastT31100k17 (m : w∈exT31100k17) : ¬gets 17 T3 ⟨true,true,false,false⟩ w := by
  simp only [exT31100k17,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact escapeT31100k17i0
  · exact escapeT31100k17i1
  · exact escapeT31100k17i2
  · exact escapeT31100k17i3
  · exact escapeT31100k17i4
  · exact escapeT31100k17i5
  · exact escapeT31100k17i6
  · exact escapeT31100k17i7
  · exact escapeT31100k17i8
  · exact escapeT31100k17i9
  · exact escapeT31100k17i10
  · exact escapeT31100k17i11
  · exact escapeT31100k17i12
  · exact escapeT31100k17i13
  · exact escapeT31100k17i14
  · exact escapeT31100k17i15
  · exact escapeT31100k17i16
  · exact escapeT31100k17i17

end Gate66
