import Plus.Gate66GroupP1
import Plus.Gate66GroupP2
import Plus.Gate66GroupP3
import Plus.Gate66GroupT1
import Plus.Gate66GroupT2
import Plus.Gate66GroupT3
import Plus.Gate66GroupT4
import Plus.Gate66GroupT5
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def rows10 := (((groupP1k10 ++ groupP2k10) ++ (groupP3k10 ++ groupT1k10)) ++ ((groupT2k10 ++ groupT3k10) ++ (groupT4k10 ++ groupT5k10)))
theorem records10 : Report 10 rows10 671 10 :=
  (join (join (join reportP1k10 reportP2k10) (join reportP3k10 reportT1k10)) (join (join reportT2k10 reportT3k10) (join reportT4k10 reportT5k10)))

theorem exact10 : labels rows10 = residualList 10 := by decide +kernel
theorem resolved10 : ClearTable 10 := reportClear records10 exact10

def rows11 := (((groupP1k11 ++ groupP2k11) ++ (groupP3k11 ++ groupT1k11)) ++ ((groupT2k11 ++ groupT3k11) ++ (groupT4k11 ++ groupT5k11)))
theorem records11 : Report 11 rows11 1228 0 :=
  (join (join (join reportP1k11 reportP2k11) (join reportP3k11 reportT1k11)) (join (join reportT2k11 reportT3k11) (join reportT4k11 reportT5k11)))

theorem exact11 : labels rows11 = residualList 11 := by decide +kernel
theorem resolved11 : ClearTable 11 := reportClear records11 exact11

def rows13 := (((groupP1k13 ++ groupP2k13) ++ (groupP3k13 ++ groupT1k13)) ++ ((groupT2k13 ++ groupT3k13) ++ (groupT4k13 ++ groupT5k13)))
theorem records13 : Report 13 rows13 2864 1 :=
  (join (join (join reportP1k13 reportP2k13) (join reportP3k13 reportT1k13)) (join (join reportT2k13 reportT3k13) (join reportT4k13 reportT5k13)))

theorem exact13 : labels rows13 = residualList 13 := by decide +kernel
theorem resolved13 : ClearTable 13 := reportClear records13 exact13

def rows17 := (((groupP1k17 ++ groupP2k17) ++ (groupP3k17 ++ groupT1k17)) ++ ((groupT2k17 ++ groupT3k17) ++ (groupT4k17 ++ groupT5k17)))
theorem records17 : Report 17 rows17 10107 23 :=
  (join (join (join reportP1k17 reportP2k17) (join reportP3k17 reportT1k17)) (join (join reportT2k17 reportT3k17) (join reportT4k17 reportT5k17)))

theorem exact17 : labels rows17 = residualList 17 := by decide +kernel
theorem resolved17 : ClearTable 17 := reportClear records17 exact17

theorem inventory :
    (reduced 10 rows10).length+(reduced 11 rows11).length+
    (reduced 13 rows13).length+(reduced 17 rows17).length=14870 ∧
    (exceptions rows10).length+(exceptions rows11).length+
    (exceptions rows13).length+(exceptions rows17).length=34 := by
  rw [records10.count,records11.count,records13.count,records17.count,
    records10.countExtra,records11.countExtra,records13.countExtra,records17.countExtra]
  decide

theorem clearTable (u : Narrow04.Index k) : ClearTable k := by
  rcases u with rfl|rfl|rfl|rfl
  · exact resolved10
  · exact resolved11
  · exact resolved13
  exact resolved17

theorem exclude (u : Narrow04.Index k) : ¬ Unresolved s k :=
  noSystem u (clearTable u)
#print axioms inventory
#print axioms clearTable
#print axioms exclude
end Gate66
