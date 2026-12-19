import Plus.Gate66Ledger
import Plus.Gate66RunT20000
import Plus.Gate66RunT20011
import Plus.Gate66RareT21000
import Plus.Gate66RunT21010
import Plus.Gate66RunT21011
import Plus.Gate66RunT21111
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private theorem completeT20000k10 : Closed 10 T2 ⟨false,false,false,false⟩ := by
  intro u m h
  have q := sweepT20000k10 m h
  simp [exT20000k10] at q

private def lineT20000k10 : List Row := [⟨T2,⟨false,false,false,false⟩,gateT20000,exT20000k10⟩]

private theorem rowT20000k10 : Report 10 lineT20000k10 7 0 :=
  one (f:=gateT20000) (ex:=exT20000k10) completeT20000k10 countT20000k10 (by decide)

private theorem completeT20011k10 : Closed 10 T2 ⟨false,false,true,true⟩ := by
  intro u m h
  have q := sweepT20011k10 m h
  simp [exT20011k10] at q

private def lineT20011k10 : List Row := [⟨T2,⟨false,false,true,true⟩,gateT20011,exT20011k10⟩]

private theorem rowT20011k10 : Report 10 lineT20011k10 0 0 :=
  one (f:=gateT20011) (ex:=exT20011k10) completeT20011k10 countT20011k10 (by decide)

private theorem completeT21000k10 : Closed 10 T2 ⟨true,false,false,false⟩ := by
  intro u m h
  have q := sweepT21000k10 m h
  exact lastT21000k10 q h

private def lineT21000k10 : List Row := [⟨T2,⟨true,false,false,false⟩,gateT21000,exT21000k10⟩]

private theorem rowT21000k10 : Report 10 lineT21000k10 34 1 :=
  one (f:=gateT21000) (ex:=exT21000k10) completeT21000k10 countT21000k10 (by decide)

private theorem completeT21010k10 : Closed 10 T2 ⟨true,false,true,false⟩ := by
  intro u m h
  have q := sweepT21010k10 m h
  simp [exT21010k10] at q

private def lineT21010k10 : List Row := [⟨T2,⟨true,false,true,false⟩,gateT21010,exT21010k10⟩]

private theorem rowT21010k10 : Report 10 lineT21010k10 15 0 :=
  one (f:=gateT21010) (ex:=exT21010k10) completeT21010k10 countT21010k10 (by decide)

private theorem completeT21011k10 : Closed 10 T2 ⟨true,false,true,true⟩ := by
  intro u m h
  have q := sweepT21011k10 m h
  simp [exT21011k10] at q

private def lineT21011k10 : List Row := [⟨T2,⟨true,false,true,true⟩,gateT21011,exT21011k10⟩]

private theorem rowT21011k10 : Report 10 lineT21011k10 5 0 :=
  one (f:=gateT21011) (ex:=exT21011k10) completeT21011k10 countT21011k10 (by decide)

private theorem completeT21111k10 : Closed 10 T2 ⟨true,true,true,true⟩ := by
  intro u m h
  have q := sweepT21111k10 m h
  simp [exT21111k10] at q

private def lineT21111k10 : List Row := [⟨T2,⟨true,true,true,true⟩,gateT21111,exT21111k10⟩]

private theorem rowT21111k10 : Report 10 lineT21111k10 4 0 :=
  one (f:=gateT21111) (ex:=exT21111k10) completeT21111k10 countT21111k10 (by decide)

def groupT2k10 := ((lineT20000k10 ++ (lineT20011k10 ++ lineT21000k10)) ++ (lineT21010k10 ++ (lineT21011k10 ++ lineT21111k10)))
theorem reportT2k10 : Report 10 groupT2k10 65 1 :=
  (join (join rowT20000k10 (join rowT20011k10 rowT21000k10)) (join rowT21010k10 (join rowT21011k10 rowT21111k10)))

private theorem completeT20000k11 : Closed 11 T2 ⟨false,false,false,false⟩ := by
  intro u m h
  have q := sweepT20000k11 m h
  simp [exT20000k11] at q

private def lineT20000k11 : List Row := [⟨T2,⟨false,false,false,false⟩,gateT20000,exT20000k11⟩]

private theorem rowT20000k11 : Report 11 lineT20000k11 16 0 :=
  one (f:=gateT20000) (ex:=exT20000k11) completeT20000k11 countT20000k11 (by decide)

private theorem completeT20011k11 : Closed 11 T2 ⟨false,false,true,true⟩ := by
  intro u m h
  have q := sweepT20011k11 m h
  simp [exT20011k11] at q

private def lineT20011k11 : List Row := [⟨T2,⟨false,false,true,true⟩,gateT20011,exT20011k11⟩]

private theorem rowT20011k11 : Report 11 lineT20011k11 0 0 :=
  one (f:=gateT20011) (ex:=exT20011k11) completeT20011k11 countT20011k11 (by decide)

private theorem completeT21000k11 : Closed 11 T2 ⟨true,false,false,false⟩ := by
  intro u m h
  have q := sweepT21000k11 m h
  simp [exT21000k11] at q

private def lineT21000k11 : List Row := [⟨T2,⟨true,false,false,false⟩,gateT21000,exT21000k11⟩]

private theorem rowT21000k11 : Report 11 lineT21000k11 66 0 :=
  one (f:=gateT21000) (ex:=exT21000k11) completeT21000k11 countT21000k11 (by decide)

private theorem completeT21010k11 : Closed 11 T2 ⟨true,false,true,false⟩ := by
  intro u m h
  have q := sweepT21010k11 m h
  simp [exT21010k11] at q

private def lineT21010k11 : List Row := [⟨T2,⟨true,false,true,false⟩,gateT21010,exT21010k11⟩]

private theorem rowT21010k11 : Report 11 lineT21010k11 27 0 :=
  one (f:=gateT21010) (ex:=exT21010k11) completeT21010k11 countT21010k11 (by decide)

private theorem completeT21011k11 : Closed 11 T2 ⟨true,false,true,true⟩ := by
  intro u m h
  have q := sweepT21011k11 m h
  simp [exT21011k11] at q

private def lineT21011k11 : List Row := [⟨T2,⟨true,false,true,true⟩,gateT21011,exT21011k11⟩]

private theorem rowT21011k11 : Report 11 lineT21011k11 10 0 :=
  one (f:=gateT21011) (ex:=exT21011k11) completeT21011k11 countT21011k11 (by decide)

private theorem completeT21111k11 : Closed 11 T2 ⟨true,true,true,true⟩ := by
  intro u m h
  have q := sweepT21111k11 m h
  simp [exT21111k11] at q

private def lineT21111k11 : List Row := [⟨T2,⟨true,true,true,true⟩,gateT21111,exT21111k11⟩]

private theorem rowT21111k11 : Report 11 lineT21111k11 8 0 :=
  one (f:=gateT21111) (ex:=exT21111k11) completeT21111k11 countT21111k11 (by decide)

def groupT2k11 := ((lineT20000k11 ++ (lineT20011k11 ++ lineT21000k11)) ++ (lineT21010k11 ++ (lineT21011k11 ++ lineT21111k11)))
theorem reportT2k11 : Report 11 groupT2k11 127 0 :=
  (join (join rowT20000k11 (join rowT20011k11 rowT21000k11)) (join rowT21010k11 (join rowT21011k11 rowT21111k11)))

private theorem completeT20000k13 : Closed 13 T2 ⟨false,false,false,false⟩ := by
  intro u m h
  have q := sweepT20000k13 m h
  simp [exT20000k13] at q

private def lineT20000k13 : List Row := [⟨T2,⟨false,false,false,false⟩,gateT20000,exT20000k13⟩]

private theorem rowT20000k13 : Report 13 lineT20000k13 38 0 :=
  one (f:=gateT20000) (ex:=exT20000k13) completeT20000k13 countT20000k13 (by decide)

private theorem completeT20011k13 : Closed 13 T2 ⟨false,false,true,true⟩ := by
  intro u m h
  have q := sweepT20011k13 m h
  simp [exT20011k13] at q

private def lineT20011k13 : List Row := [⟨T2,⟨false,false,true,true⟩,gateT20011,exT20011k13⟩]

private theorem rowT20011k13 : Report 13 lineT20011k13 0 0 :=
  one (f:=gateT20011) (ex:=exT20011k13) completeT20011k13 countT20011k13 (by decide)

private theorem completeT21000k13 : Closed 13 T2 ⟨true,false,false,false⟩ := by
  intro u m h
  have q := sweepT21000k13 m h
  simp [exT21000k13] at q

private def lineT21000k13 : List Row := [⟨T2,⟨true,false,false,false⟩,gateT21000,exT21000k13⟩]

private theorem rowT21000k13 : Report 13 lineT21000k13 147 0 :=
  one (f:=gateT21000) (ex:=exT21000k13) completeT21000k13 countT21000k13 (by decide)

private theorem completeT21010k13 : Closed 13 T2 ⟨true,false,true,false⟩ := by
  intro u m h
  have q := sweepT21010k13 m h
  simp [exT21010k13] at q

private def lineT21010k13 : List Row := [⟨T2,⟨true,false,true,false⟩,gateT21010,exT21010k13⟩]

private theorem rowT21010k13 : Report 13 lineT21010k13 64 0 :=
  one (f:=gateT21010) (ex:=exT21010k13) completeT21010k13 countT21010k13 (by decide)

private theorem completeT21011k13 : Closed 13 T2 ⟨true,false,true,true⟩ := by
  intro u m h
  have q := sweepT21011k13 m h
  simp [exT21011k13] at q

private def lineT21011k13 : List Row := [⟨T2,⟨true,false,true,true⟩,gateT21011,exT21011k13⟩]

private theorem rowT21011k13 : Report 13 lineT21011k13 25 0 :=
  one (f:=gateT21011) (ex:=exT21011k13) completeT21011k13 countT21011k13 (by decide)

private theorem completeT21111k13 : Closed 13 T2 ⟨true,true,true,true⟩ := by
  intro u m h
  have q := sweepT21111k13 m h
  simp [exT21111k13] at q

private def lineT21111k13 : List Row := [⟨T2,⟨true,true,true,true⟩,gateT21111,exT21111k13⟩]

private theorem rowT21111k13 : Report 13 lineT21111k13 20 0 :=
  one (f:=gateT21111) (ex:=exT21111k13) completeT21111k13 countT21111k13 (by decide)

def groupT2k13 := ((lineT20000k13 ++ (lineT20011k13 ++ lineT21000k13)) ++ (lineT21010k13 ++ (lineT21011k13 ++ lineT21111k13)))
theorem reportT2k13 : Report 13 groupT2k13 294 0 :=
  (join (join rowT20000k13 (join rowT20011k13 rowT21000k13)) (join rowT21010k13 (join rowT21011k13 rowT21111k13)))

private theorem completeT20000k17 : Closed 17 T2 ⟨false,false,false,false⟩ := by
  intro u m h
  have q := sweepT20000k17 m h
  simp [exT20000k17] at q

private def lineT20000k17 : List Row := [⟨T2,⟨false,false,false,false⟩,gateT20000,exT20000k17⟩]

private theorem rowT20000k17 : Report 17 lineT20000k17 148 0 :=
  one (f:=gateT20000) (ex:=exT20000k17) completeT20000k17 countT20000k17 (by decide)

private theorem completeT20011k17 : Closed 17 T2 ⟨false,false,true,true⟩ := by
  intro u m h
  have q := sweepT20011k17 m h
  simp [exT20011k17] at q

private def lineT20011k17 : List Row := [⟨T2,⟨false,false,true,true⟩,gateT20011,exT20011k17⟩]

private theorem rowT20011k17 : Report 17 lineT20011k17 7 0 :=
  one (f:=gateT20011) (ex:=exT20011k17) completeT20011k17 countT20011k17 (by decide)

private theorem completeT21000k17 : Closed 17 T2 ⟨true,false,false,false⟩ := by
  intro u m h
  have q := sweepT21000k17 m h
  simp [exT21000k17] at q

private def lineT21000k17 : List Row := [⟨T2,⟨true,false,false,false⟩,gateT21000,exT21000k17⟩]

private theorem rowT21000k17 : Report 17 lineT21000k17 481 0 :=
  one (f:=gateT21000) (ex:=exT21000k17) completeT21000k17 countT21000k17 (by decide)

private theorem completeT21010k17 : Closed 17 T2 ⟨true,false,true,false⟩ := by
  intro u m h
  have q := sweepT21010k17 m h
  simp [exT21010k17] at q

private def lineT21010k17 : List Row := [⟨T2,⟨true,false,true,false⟩,gateT21010,exT21010k17⟩]

private theorem rowT21010k17 : Report 17 lineT21010k17 234 0 :=
  one (f:=gateT21010) (ex:=exT21010k17) completeT21010k17 countT21010k17 (by decide)

private theorem completeT21011k17 : Closed 17 T2 ⟨true,false,true,true⟩ := by
  intro u m h
  have q := sweepT21011k17 m h
  simp [exT21011k17] at q

private def lineT21011k17 : List Row := [⟨T2,⟨true,false,true,true⟩,gateT21011,exT21011k17⟩]

private theorem rowT21011k17 : Report 17 lineT21011k17 82 0 :=
  one (f:=gateT21011) (ex:=exT21011k17) completeT21011k17 countT21011k17 (by decide)

private theorem completeT21111k17 : Closed 17 T2 ⟨true,true,true,true⟩ := by
  intro u m h
  have q := sweepT21111k17 m h
  simp [exT21111k17] at q

private def lineT21111k17 : List Row := [⟨T2,⟨true,true,true,true⟩,gateT21111,exT21111k17⟩]

private theorem rowT21111k17 : Report 17 lineT21111k17 77 0 :=
  one (f:=gateT21111) (ex:=exT21111k17) completeT21111k17 countT21111k17 (by decide)

def groupT2k17 := ((lineT20000k17 ++ (lineT20011k17 ++ lineT21000k17)) ++ (lineT21010k17 ++ (lineT21011k17 ++ lineT21111k17)))
theorem reportT2k17 : Report 17 groupT2k17 1029 0 :=
  (join (join rowT20000k17 (join rowT20011k17 rowT21000k17)) (join rowT21010k17 (join rowT21011k17 rowT21111k17)))

#print axioms reportT2k17
end Gate66
