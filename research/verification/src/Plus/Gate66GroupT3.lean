import Plus.Gate66Ledger
import Plus.Gate66RunT30000
import Plus.Gate66RunT30100
import Plus.Gate66RunT30101
import Plus.Gate66RunT31000
import Plus.Gate66RunT31010
import Plus.Gate66RunT31011
import Plus.Gate66RareT31100
import Plus.Gate66RunT31101
import Plus.Gate66RunT31110
import Plus.Gate66RunT31111
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private theorem completeT30000k10 : Closed 10 T3 ⟨false,false,false,false⟩ := by
  intro u m h
  have q := sweepT30000k10 m h
  simp [exT30000k10] at q

private def lineT30000k10 : List Row := [⟨T3,⟨false,false,false,false⟩,gateT30000,exT30000k10⟩]

private theorem rowT30000k10 : Report 10 lineT30000k10 0 0 :=
  one (f:=gateT30000) (ex:=exT30000k10) completeT30000k10 countT30000k10 (by decide)

private theorem completeT30100k10 : Closed 10 T3 ⟨false,true,false,false⟩ := by
  intro u m h
  have q := sweepT30100k10 m h
  simp [exT30100k10] at q

private def lineT30100k10 : List Row := [⟨T3,⟨false,true,false,false⟩,gateT30100,exT30100k10⟩]

private theorem rowT30100k10 : Report 10 lineT30100k10 5 0 :=
  one (f:=gateT30100) (ex:=exT30100k10) completeT30100k10 countT30100k10 (by decide)

private theorem completeT30101k10 : Closed 10 T3 ⟨false,true,false,true⟩ := by
  intro u m h
  have q := sweepT30101k10 m h
  simp [exT30101k10] at q

private def lineT30101k10 : List Row := [⟨T3,⟨false,true,false,true⟩,gateT30101,exT30101k10⟩]

private theorem rowT30101k10 : Report 10 lineT30101k10 0 0 :=
  one (f:=gateT30101) (ex:=exT30101k10) completeT30101k10 countT30101k10 (by decide)

private theorem completeT31000k10 : Closed 10 T3 ⟨true,false,false,false⟩ := by
  intro u m h
  have q := sweepT31000k10 m h
  simp [exT31000k10] at q

private def lineT31000k10 : List Row := [⟨T3,⟨true,false,false,false⟩,gateT31000,exT31000k10⟩]

private theorem rowT31000k10 : Report 10 lineT31000k10 4 0 :=
  one (f:=gateT31000) (ex:=exT31000k10) completeT31000k10 countT31000k10 (by decide)

private theorem completeT31010k10 : Closed 10 T3 ⟨true,false,true,false⟩ := by
  intro u m h
  have q := sweepT31010k10 m h
  simp [exT31010k10] at q

private def lineT31010k10 : List Row := [⟨T3,⟨true,false,true,false⟩,gateT31010,exT31010k10⟩]

private theorem rowT31010k10 : Report 10 lineT31010k10 2 0 :=
  one (f:=gateT31010) (ex:=exT31010k10) completeT31010k10 countT31010k10 (by decide)

private theorem completeT31011k10 : Closed 10 T3 ⟨true,false,true,true⟩ := by
  intro u m h
  have q := sweepT31011k10 m h
  simp [exT31011k10] at q

private def lineT31011k10 : List Row := [⟨T3,⟨true,false,true,true⟩,gateT31011,exT31011k10⟩]

private theorem rowT31011k10 : Report 10 lineT31011k10 0 0 :=
  one (f:=gateT31011) (ex:=exT31011k10) completeT31011k10 countT31011k10 (by decide)

private theorem completeT31100k10 : Closed 10 T3 ⟨true,true,false,false⟩ := by
  intro u m h
  have q := sweepT31100k10 m h
  exact lastT31100k10 q h

private def lineT31100k10 : List Row := [⟨T3,⟨true,true,false,false⟩,gateT31100,exT31100k10⟩]

private theorem rowT31100k10 : Report 10 lineT31100k10 41 8 :=
  one (f:=gateT31100) (ex:=exT31100k10) completeT31100k10 countT31100k10 (by decide)

private theorem completeT31101k10 : Closed 10 T3 ⟨true,true,false,true⟩ := by
  intro u m h
  have q := sweepT31101k10 m h
  simp [exT31101k10] at q

private def lineT31101k10 : List Row := [⟨T3,⟨true,true,false,true⟩,gateT31101,exT31101k10⟩]

private theorem rowT31101k10 : Report 10 lineT31101k10 2 0 :=
  one (f:=gateT31101) (ex:=exT31101k10) completeT31101k10 countT31101k10 (by decide)

private theorem completeT31110k10 : Closed 10 T3 ⟨true,true,true,false⟩ := by
  intro u m h
  have q := sweepT31110k10 m h
  simp [exT31110k10] at q

private def lineT31110k10 : List Row := [⟨T3,⟨true,true,true,false⟩,gateT31110,exT31110k10⟩]

private theorem rowT31110k10 : Report 10 lineT31110k10 15 0 :=
  one (f:=gateT31110) (ex:=exT31110k10) completeT31110k10 countT31110k10 (by decide)

private theorem completeT31111k10 : Closed 10 T3 ⟨true,true,true,true⟩ := by
  intro u m h
  have q := sweepT31111k10 m h
  simp [exT31111k10] at q

private def lineT31111k10 : List Row := [⟨T3,⟨true,true,true,true⟩,gateT31111,exT31111k10⟩]

private theorem rowT31111k10 : Report 10 lineT31111k10 5 0 :=
  one (f:=gateT31111) (ex:=exT31111k10) completeT31111k10 countT31111k10 (by decide)

def groupT3k10 := (((lineT30000k10 ++ lineT30100k10) ++ (lineT30101k10 ++ (lineT31000k10 ++ lineT31010k10))) ++ ((lineT31011k10 ++ lineT31100k10) ++ (lineT31101k10 ++ (lineT31110k10 ++ lineT31111k10))))
theorem reportT3k10 : Report 10 groupT3k10 74 8 :=
  (join (join (join rowT30000k10 rowT30100k10) (join rowT30101k10 (join rowT31000k10 rowT31010k10))) (join (join rowT31011k10 rowT31100k10) (join rowT31101k10 (join rowT31110k10 rowT31111k10))))

private theorem completeT30000k11 : Closed 11 T3 ⟨false,false,false,false⟩ := by
  intro u m h
  have q := sweepT30000k11 m h
  simp [exT30000k11] at q

private def lineT30000k11 : List Row := [⟨T3,⟨false,false,false,false⟩,gateT30000,exT30000k11⟩]

private theorem rowT30000k11 : Report 11 lineT30000k11 0 0 :=
  one (f:=gateT30000) (ex:=exT30000k11) completeT30000k11 countT30000k11 (by decide)

private theorem completeT30100k11 : Closed 11 T3 ⟨false,true,false,false⟩ := by
  intro u m h
  have q := sweepT30100k11 m h
  simp [exT30100k11] at q

private def lineT30100k11 : List Row := [⟨T3,⟨false,true,false,false⟩,gateT30100,exT30100k11⟩]

private theorem rowT30100k11 : Report 11 lineT30100k11 7 0 :=
  one (f:=gateT30100) (ex:=exT30100k11) completeT30100k11 countT30100k11 (by decide)

private theorem completeT30101k11 : Closed 11 T3 ⟨false,true,false,true⟩ := by
  intro u m h
  have q := sweepT30101k11 m h
  simp [exT30101k11] at q

private def lineT30101k11 : List Row := [⟨T3,⟨false,true,false,true⟩,gateT30101,exT30101k11⟩]

private theorem rowT30101k11 : Report 11 lineT30101k11 0 0 :=
  one (f:=gateT30101) (ex:=exT30101k11) completeT30101k11 countT30101k11 (by decide)

private theorem completeT31000k11 : Closed 11 T3 ⟨true,false,false,false⟩ := by
  intro u m h
  have q := sweepT31000k11 m h
  simp [exT31000k11] at q

private def lineT31000k11 : List Row := [⟨T3,⟨true,false,false,false⟩,gateT31000,exT31000k11⟩]

private theorem rowT31000k11 : Report 11 lineT31000k11 6 0 :=
  one (f:=gateT31000) (ex:=exT31000k11) completeT31000k11 countT31000k11 (by decide)

private theorem completeT31010k11 : Closed 11 T3 ⟨true,false,true,false⟩ := by
  intro u m h
  have q := sweepT31010k11 m h
  simp [exT31010k11] at q

private def lineT31010k11 : List Row := [⟨T3,⟨true,false,true,false⟩,gateT31010,exT31010k11⟩]

private theorem rowT31010k11 : Report 11 lineT31010k11 5 0 :=
  one (f:=gateT31010) (ex:=exT31010k11) completeT31010k11 countT31010k11 (by decide)

private theorem completeT31011k11 : Closed 11 T3 ⟨true,false,true,true⟩ := by
  intro u m h
  have q := sweepT31011k11 m h
  simp [exT31011k11] at q

private def lineT31011k11 : List Row := [⟨T3,⟨true,false,true,true⟩,gateT31011,exT31011k11⟩]

private theorem rowT31011k11 : Report 11 lineT31011k11 0 0 :=
  one (f:=gateT31011) (ex:=exT31011k11) completeT31011k11 countT31011k11 (by decide)

private theorem completeT31100k11 : Closed 11 T3 ⟨true,true,false,false⟩ := by
  intro u m h
  have q := sweepT31100k11 m h
  simp [exT31100k11] at q

private def lineT31100k11 : List Row := [⟨T3,⟨true,true,false,false⟩,gateT31100,exT31100k11⟩]

private theorem rowT31100k11 : Report 11 lineT31100k11 77 0 :=
  one (f:=gateT31100) (ex:=exT31100k11) completeT31100k11 countT31100k11 (by decide)

private theorem completeT31101k11 : Closed 11 T3 ⟨true,true,false,true⟩ := by
  intro u m h
  have q := sweepT31101k11 m h
  simp [exT31101k11] at q

private def lineT31101k11 : List Row := [⟨T3,⟨true,true,false,true⟩,gateT31101,exT31101k11⟩]

private theorem rowT31101k11 : Report 11 lineT31101k11 5 0 :=
  one (f:=gateT31101) (ex:=exT31101k11) completeT31101k11 countT31101k11 (by decide)

private theorem completeT31110k11 : Closed 11 T3 ⟨true,true,true,false⟩ := by
  intro u m h
  have q := sweepT31110k11 m h
  simp [exT31110k11] at q

private def lineT31110k11 : List Row := [⟨T3,⟨true,true,true,false⟩,gateT31110,exT31110k11⟩]

private theorem rowT31110k11 : Report 11 lineT31110k11 24 0 :=
  one (f:=gateT31110) (ex:=exT31110k11) completeT31110k11 countT31110k11 (by decide)

private theorem completeT31111k11 : Closed 11 T3 ⟨true,true,true,true⟩ := by
  intro u m h
  have q := sweepT31111k11 m h
  simp [exT31111k11] at q

private def lineT31111k11 : List Row := [⟨T3,⟨true,true,true,true⟩,gateT31111,exT31111k11⟩]

private theorem rowT31111k11 : Report 11 lineT31111k11 9 0 :=
  one (f:=gateT31111) (ex:=exT31111k11) completeT31111k11 countT31111k11 (by decide)

def groupT3k11 := (((lineT30000k11 ++ lineT30100k11) ++ (lineT30101k11 ++ (lineT31000k11 ++ lineT31010k11))) ++ ((lineT31011k11 ++ lineT31100k11) ++ (lineT31101k11 ++ (lineT31110k11 ++ lineT31111k11))))
theorem reportT3k11 : Report 11 groupT3k11 133 0 :=
  (join (join (join rowT30000k11 rowT30100k11) (join rowT30101k11 (join rowT31000k11 rowT31010k11))) (join (join rowT31011k11 rowT31100k11) (join rowT31101k11 (join rowT31110k11 rowT31111k11))))

private theorem completeT30000k13 : Closed 13 T3 ⟨false,false,false,false⟩ := by
  intro u m h
  have q := sweepT30000k13 m h
  simp [exT30000k13] at q

private def lineT30000k13 : List Row := [⟨T3,⟨false,false,false,false⟩,gateT30000,exT30000k13⟩]

private theorem rowT30000k13 : Report 13 lineT30000k13 0 0 :=
  one (f:=gateT30000) (ex:=exT30000k13) completeT30000k13 countT30000k13 (by decide)

private theorem completeT30100k13 : Closed 13 T3 ⟨false,true,false,false⟩ := by
  intro u m h
  have q := sweepT30100k13 m h
  simp [exT30100k13] at q

private def lineT30100k13 : List Row := [⟨T3,⟨false,true,false,false⟩,gateT30100,exT30100k13⟩]

private theorem rowT30100k13 : Report 13 lineT30100k13 21 0 :=
  one (f:=gateT30100) (ex:=exT30100k13) completeT30100k13 countT30100k13 (by decide)

private theorem completeT30101k13 : Closed 13 T3 ⟨false,true,false,true⟩ := by
  intro u m h
  have q := sweepT30101k13 m h
  simp [exT30101k13] at q

private def lineT30101k13 : List Row := [⟨T3,⟨false,true,false,true⟩,gateT30101,exT30101k13⟩]

private theorem rowT30101k13 : Report 13 lineT30101k13 1 0 :=
  one (f:=gateT30101) (ex:=exT30101k13) completeT30101k13 countT30101k13 (by decide)

private theorem completeT31000k13 : Closed 13 T3 ⟨true,false,false,false⟩ := by
  intro u m h
  have q := sweepT31000k13 m h
  simp [exT31000k13] at q

private def lineT31000k13 : List Row := [⟨T3,⟨true,false,false,false⟩,gateT31000,exT31000k13⟩]

private theorem rowT31000k13 : Report 13 lineT31000k13 17 0 :=
  one (f:=gateT31000) (ex:=exT31000k13) completeT31000k13 countT31000k13 (by decide)

private theorem completeT31010k13 : Closed 13 T3 ⟨true,false,true,false⟩ := by
  intro u m h
  have q := sweepT31010k13 m h
  simp [exT31010k13] at q

private def lineT31010k13 : List Row := [⟨T3,⟨true,false,true,false⟩,gateT31010,exT31010k13⟩]

private theorem rowT31010k13 : Report 13 lineT31010k13 15 0 :=
  one (f:=gateT31010) (ex:=exT31010k13) completeT31010k13 countT31010k13 (by decide)

private theorem completeT31011k13 : Closed 13 T3 ⟨true,false,true,true⟩ := by
  intro u m h
  have q := sweepT31011k13 m h
  simp [exT31011k13] at q

private def lineT31011k13 : List Row := [⟨T3,⟨true,false,true,true⟩,gateT31011,exT31011k13⟩]

private theorem rowT31011k13 : Report 13 lineT31011k13 0 0 :=
  one (f:=gateT31011) (ex:=exT31011k13) completeT31011k13 countT31011k13 (by decide)

private theorem completeT31100k13 : Closed 13 T3 ⟨true,true,false,false⟩ := by
  intro u m h
  have q := sweepT31100k13 m h
  simp [exT31100k13] at q

private def lineT31100k13 : List Row := [⟨T3,⟨true,true,false,false⟩,gateT31100,exT31100k13⟩]

private theorem rowT31100k13 : Report 13 lineT31100k13 165 0 :=
  one (f:=gateT31100) (ex:=exT31100k13) completeT31100k13 countT31100k13 (by decide)

private theorem completeT31101k13 : Closed 13 T3 ⟨true,true,false,true⟩ := by
  intro u m h
  have q := sweepT31101k13 m h
  simp [exT31101k13] at q

private def lineT31101k13 : List Row := [⟨T3,⟨true,true,false,true⟩,gateT31101,exT31101k13⟩]

private theorem rowT31101k13 : Report 13 lineT31101k13 12 0 :=
  one (f:=gateT31101) (ex:=exT31101k13) completeT31101k13 countT31101k13 (by decide)

private theorem completeT31110k13 : Closed 13 T3 ⟨true,true,true,false⟩ := by
  intro u m h
  have q := sweepT31110k13 m h
  simp [exT31110k13] at q

private def lineT31110k13 : List Row := [⟨T3,⟨true,true,true,false⟩,gateT31110,exT31110k13⟩]

private theorem rowT31110k13 : Report 13 lineT31110k13 57 0 :=
  one (f:=gateT31110) (ex:=exT31110k13) completeT31110k13 countT31110k13 (by decide)

private theorem completeT31111k13 : Closed 13 T3 ⟨true,true,true,true⟩ := by
  intro u m h
  have q := sweepT31111k13 m h
  simp [exT31111k13] at q

private def lineT31111k13 : List Row := [⟨T3,⟨true,true,true,true⟩,gateT31111,exT31111k13⟩]

private theorem rowT31111k13 : Report 13 lineT31111k13 22 0 :=
  one (f:=gateT31111) (ex:=exT31111k13) completeT31111k13 countT31111k13 (by decide)

def groupT3k13 := (((lineT30000k13 ++ lineT30100k13) ++ (lineT30101k13 ++ (lineT31000k13 ++ lineT31010k13))) ++ ((lineT31011k13 ++ lineT31100k13) ++ (lineT31101k13 ++ (lineT31110k13 ++ lineT31111k13))))
theorem reportT3k13 : Report 13 groupT3k13 310 0 :=
  (join (join (join rowT30000k13 rowT30100k13) (join rowT30101k13 (join rowT31000k13 rowT31010k13))) (join (join rowT31011k13 rowT31100k13) (join rowT31101k13 (join rowT31110k13 rowT31111k13))))

private theorem completeT30000k17 : Closed 17 T3 ⟨false,false,false,false⟩ := by
  intro u m h
  have q := sweepT30000k17 m h
  simp [exT30000k17] at q

private def lineT30000k17 : List Row := [⟨T3,⟨false,false,false,false⟩,gateT30000,exT30000k17⟩]

private theorem rowT30000k17 : Report 17 lineT30000k17 0 0 :=
  one (f:=gateT30000) (ex:=exT30000k17) completeT30000k17 countT30000k17 (by decide)

private theorem completeT30100k17 : Closed 17 T3 ⟨false,true,false,false⟩ := by
  intro u m h
  have q := sweepT30100k17 m h
  simp [exT30100k17] at q

private def lineT30100k17 : List Row := [⟨T3,⟨false,true,false,false⟩,gateT30100,exT30100k17⟩]

private theorem rowT30100k17 : Report 17 lineT30100k17 88 0 :=
  one (f:=gateT30100) (ex:=exT30100k17) completeT30100k17 countT30100k17 (by decide)

private theorem completeT30101k17 : Closed 17 T3 ⟨false,true,false,true⟩ := by
  intro u m h
  have q := sweepT30101k17 m h
  simp [exT30101k17] at q

private def lineT30101k17 : List Row := [⟨T3,⟨false,true,false,true⟩,gateT30101,exT30101k17⟩]

private theorem rowT30101k17 : Report 17 lineT30101k17 9 0 :=
  one (f:=gateT30101) (ex:=exT30101k17) completeT30101k17 countT30101k17 (by decide)

private theorem completeT31000k17 : Closed 17 T3 ⟨true,false,false,false⟩ := by
  intro u m h
  have q := sweepT31000k17 m h
  simp [exT31000k17] at q

private def lineT31000k17 : List Row := [⟨T3,⟨true,false,false,false⟩,gateT31000,exT31000k17⟩]

private theorem rowT31000k17 : Report 17 lineT31000k17 79 0 :=
  one (f:=gateT31000) (ex:=exT31000k17) completeT31000k17 countT31000k17 (by decide)

private theorem completeT31010k17 : Closed 17 T3 ⟨true,false,true,false⟩ := by
  intro u m h
  have q := sweepT31010k17 m h
  simp [exT31010k17] at q

private def lineT31010k17 : List Row := [⟨T3,⟨true,false,true,false⟩,gateT31010,exT31010k17⟩]

private theorem rowT31010k17 : Report 17 lineT31010k17 70 0 :=
  one (f:=gateT31010) (ex:=exT31010k17) completeT31010k17 countT31010k17 (by decide)

private theorem completeT31011k17 : Closed 17 T3 ⟨true,false,true,true⟩ := by
  intro u m h
  have q := sweepT31011k17 m h
  simp [exT31011k17] at q

private def lineT31011k17 : List Row := [⟨T3,⟨true,false,true,true⟩,gateT31011,exT31011k17⟩]

private theorem rowT31011k17 : Report 17 lineT31011k17 2 0 :=
  one (f:=gateT31011) (ex:=exT31011k17) completeT31011k17 countT31011k17 (by decide)

private theorem completeT31100k17 : Closed 17 T3 ⟨true,true,false,false⟩ := by
  intro u m h
  have q := sweepT31100k17 m h
  exact lastT31100k17 q h

private def lineT31100k17 : List Row := [⟨T3,⟨true,true,false,false⟩,gateT31100,exT31100k17⟩]

private theorem rowT31100k17 : Report 17 lineT31100k17 554 18 :=
  one (f:=gateT31100) (ex:=exT31100k17) completeT31100k17 countT31100k17 (by decide)

private theorem completeT31101k17 : Closed 17 T3 ⟨true,true,false,true⟩ := by
  intro u m h
  have q := sweepT31101k17 m h
  simp [exT31101k17] at q

private def lineT31101k17 : List Row := [⟨T3,⟨true,true,false,true⟩,gateT31101,exT31101k17⟩]

private theorem rowT31101k17 : Report 17 lineT31101k17 57 0 :=
  one (f:=gateT31101) (ex:=exT31101k17) completeT31101k17 countT31101k17 (by decide)

private theorem completeT31110k17 : Closed 17 T3 ⟨true,true,true,false⟩ := by
  intro u m h
  have q := sweepT31110k17 m h
  simp [exT31110k17] at q

private def lineT31110k17 : List Row := [⟨T3,⟨true,true,true,false⟩,gateT31110,exT31110k17⟩]

private theorem rowT31110k17 : Report 17 lineT31110k17 201 0 :=
  one (f:=gateT31110) (ex:=exT31110k17) completeT31110k17 countT31110k17 (by decide)

private theorem completeT31111k17 : Closed 17 T3 ⟨true,true,true,true⟩ := by
  intro u m h
  have q := sweepT31111k17 m h
  simp [exT31111k17] at q

private def lineT31111k17 : List Row := [⟨T3,⟨true,true,true,true⟩,gateT31111,exT31111k17⟩]

private theorem rowT31111k17 : Report 17 lineT31111k17 92 0 :=
  one (f:=gateT31111) (ex:=exT31111k17) completeT31111k17 countT31111k17 (by decide)

def groupT3k17 := (((lineT30000k17 ++ lineT30100k17) ++ (lineT30101k17 ++ (lineT31000k17 ++ lineT31010k17))) ++ ((lineT31011k17 ++ lineT31100k17) ++ (lineT31101k17 ++ (lineT31110k17 ++ lineT31111k17))))
theorem reportT3k17 : Report 17 groupT3k17 1152 18 :=
  (join (join (join rowT30000k17 rowT30100k17) (join rowT30101k17 (join rowT31000k17 rowT31010k17))) (join (join rowT31011k17 rowT31100k17) (join rowT31101k17 (join rowT31110k17 rowT31111k17))))

#print axioms reportT3k17
end Gate66
