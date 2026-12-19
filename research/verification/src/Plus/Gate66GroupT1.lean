import Plus.Gate66Ledger
import Plus.Gate66RunT10111
import Plus.Gate66RunT11000
import Plus.Gate66RunT11001
import Plus.Gate66RunT11100
import Plus.Gate66RunT11101
import Plus.Gate66RunT11111
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private theorem completeT10111k10 : Closed 10 T1 ⟨false,true,true,true⟩ := by
  intro u m h
  have q := sweepT10111k10 m h
  simp [exT10111k10] at q

private def lineT10111k10 : List Row := [⟨T1,⟨false,true,true,true⟩,gateT10111,exT10111k10⟩]

private theorem rowT10111k10 : Report 10 lineT10111k10 0 0 :=
  one (f:=gateT10111) (ex:=exT10111k10) completeT10111k10 countT10111k10 (by decide)

private theorem completeT11000k10 : Closed 10 T1 ⟨true,false,false,false⟩ := by
  intro u m h
  have q := sweepT11000k10 m h
  simp [exT11000k10] at q

private def lineT11000k10 : List Row := [⟨T1,⟨true,false,false,false⟩,gateT11000,exT11000k10⟩]

private theorem rowT11000k10 : Report 10 lineT11000k10 9 0 :=
  one (f:=gateT11000) (ex:=exT11000k10) completeT11000k10 countT11000k10 (by decide)

private theorem completeT11001k10 : Closed 10 T1 ⟨true,false,false,true⟩ := by
  intro u m h
  have q := sweepT11001k10 m h
  simp [exT11001k10] at q

private def lineT11001k10 : List Row := [⟨T1,⟨true,false,false,true⟩,gateT11001,exT11001k10⟩]

private theorem rowT11001k10 : Report 10 lineT11001k10 0 0 :=
  one (f:=gateT11001) (ex:=exT11001k10) completeT11001k10 countT11001k10 (by decide)

private theorem completeT11100k10 : Closed 10 T1 ⟨true,true,false,false⟩ := by
  intro u m h
  have q := sweepT11100k10 m h
  simp [exT11100k10] at q

private def lineT11100k10 : List Row := [⟨T1,⟨true,true,false,false⟩,gateT11100,exT11100k10⟩]

private theorem rowT11100k10 : Report 10 lineT11100k10 44 0 :=
  one (f:=gateT11100) (ex:=exT11100k10) completeT11100k10 countT11100k10 (by decide)

private theorem completeT11101k10 : Closed 10 T1 ⟨true,true,false,true⟩ := by
  intro u m h
  have q := sweepT11101k10 m h
  simp [exT11101k10] at q

private def lineT11101k10 : List Row := [⟨T1,⟨true,true,false,true⟩,gateT11101,exT11101k10⟩]

private theorem rowT11101k10 : Report 10 lineT11101k10 10 0 :=
  one (f:=gateT11101) (ex:=exT11101k10) completeT11101k10 countT11101k10 (by decide)

private theorem completeT11111k10 : Closed 10 T1 ⟨true,true,true,true⟩ := by
  intro u m h
  have q := sweepT11111k10 m h
  simp [exT11111k10] at q

private def lineT11111k10 : List Row := [⟨T1,⟨true,true,true,true⟩,gateT11111,exT11111k10⟩]

private theorem rowT11111k10 : Report 10 lineT11111k10 4 0 :=
  one (f:=gateT11111) (ex:=exT11111k10) completeT11111k10 countT11111k10 (by decide)

def groupT1k10 := ((lineT10111k10 ++ (lineT11000k10 ++ lineT11001k10)) ++ (lineT11100k10 ++ (lineT11101k10 ++ lineT11111k10)))
theorem reportT1k10 : Report 10 groupT1k10 67 0 :=
  (join (join rowT10111k10 (join rowT11000k10 rowT11001k10)) (join rowT11100k10 (join rowT11101k10 rowT11111k10)))

private theorem completeT10111k11 : Closed 11 T1 ⟨false,true,true,true⟩ := by
  intro u m h
  have q := sweepT10111k11 m h
  simp [exT10111k11] at q

private def lineT10111k11 : List Row := [⟨T1,⟨false,true,true,true⟩,gateT10111,exT10111k11⟩]

private theorem rowT10111k11 : Report 11 lineT10111k11 0 0 :=
  one (f:=gateT10111) (ex:=exT10111k11) completeT10111k11 countT10111k11 (by decide)

private theorem completeT11000k11 : Closed 11 T1 ⟨true,false,false,false⟩ := by
  intro u m h
  have q := sweepT11000k11 m h
  simp [exT11000k11] at q

private def lineT11000k11 : List Row := [⟨T1,⟨true,false,false,false⟩,gateT11000,exT11000k11⟩]

private theorem rowT11000k11 : Report 11 lineT11000k11 20 0 :=
  one (f:=gateT11000) (ex:=exT11000k11) completeT11000k11 countT11000k11 (by decide)

private theorem completeT11001k11 : Closed 11 T1 ⟨true,false,false,true⟩ := by
  intro u m h
  have q := sweepT11001k11 m h
  simp [exT11001k11] at q

private def lineT11001k11 : List Row := [⟨T1,⟨true,false,false,true⟩,gateT11001,exT11001k11⟩]

private theorem rowT11001k11 : Report 11 lineT11001k11 0 0 :=
  one (f:=gateT11001) (ex:=exT11001k11) completeT11001k11 countT11001k11 (by decide)

private theorem completeT11100k11 : Closed 11 T1 ⟨true,true,false,false⟩ := by
  intro u m h
  have q := sweepT11100k11 m h
  simp [exT11100k11] at q

private def lineT11100k11 : List Row := [⟨T1,⟨true,true,false,false⟩,gateT11100,exT11100k11⟩]

private theorem rowT11100k11 : Report 11 lineT11100k11 76 0 :=
  one (f:=gateT11100) (ex:=exT11100k11) completeT11100k11 countT11100k11 (by decide)

private theorem completeT11101k11 : Closed 11 T1 ⟨true,true,false,true⟩ := by
  intro u m h
  have q := sweepT11101k11 m h
  simp [exT11101k11] at q

private def lineT11101k11 : List Row := [⟨T1,⟨true,true,false,true⟩,gateT11101,exT11101k11⟩]

private theorem rowT11101k11 : Report 11 lineT11101k11 18 0 :=
  one (f:=gateT11101) (ex:=exT11101k11) completeT11101k11 countT11101k11 (by decide)

private theorem completeT11111k11 : Closed 11 T1 ⟨true,true,true,true⟩ := by
  intro u m h
  have q := sweepT11111k11 m h
  simp [exT11111k11] at q

private def lineT11111k11 : List Row := [⟨T1,⟨true,true,true,true⟩,gateT11111,exT11111k11⟩]

private theorem rowT11111k11 : Report 11 lineT11111k11 9 0 :=
  one (f:=gateT11111) (ex:=exT11111k11) completeT11111k11 countT11111k11 (by decide)

def groupT1k11 := ((lineT10111k11 ++ (lineT11000k11 ++ lineT11001k11)) ++ (lineT11100k11 ++ (lineT11101k11 ++ lineT11111k11)))
theorem reportT1k11 : Report 11 groupT1k11 123 0 :=
  (join (join rowT10111k11 (join rowT11000k11 rowT11001k11)) (join rowT11100k11 (join rowT11101k11 rowT11111k11)))

private theorem completeT10111k13 : Closed 13 T1 ⟨false,true,true,true⟩ := by
  intro u m h
  have q := sweepT10111k13 m h
  simp [exT10111k13] at q

private def lineT10111k13 : List Row := [⟨T1,⟨false,true,true,true⟩,gateT10111,exT10111k13⟩]

private theorem rowT10111k13 : Report 13 lineT10111k13 1 0 :=
  one (f:=gateT10111) (ex:=exT10111k13) completeT10111k13 countT10111k13 (by decide)

private theorem completeT11000k13 : Closed 13 T1 ⟨true,false,false,false⟩ := by
  intro u m h
  have q := sweepT11000k13 m h
  simp [exT11000k13] at q

private def lineT11000k13 : List Row := [⟨T1,⟨true,false,false,false⟩,gateT11000,exT11000k13⟩]

private theorem rowT11000k13 : Report 13 lineT11000k13 49 0 :=
  one (f:=gateT11000) (ex:=exT11000k13) completeT11000k13 countT11000k13 (by decide)

private theorem completeT11001k13 : Closed 13 T1 ⟨true,false,false,true⟩ := by
  intro u m h
  have q := sweepT11001k13 m h
  simp [exT11001k13] at q

private def lineT11001k13 : List Row := [⟨T1,⟨true,false,false,true⟩,gateT11001,exT11001k13⟩]

private theorem rowT11001k13 : Report 13 lineT11001k13 2 0 :=
  one (f:=gateT11001) (ex:=exT11001k13) completeT11001k13 countT11001k13 (by decide)

private theorem completeT11100k13 : Closed 13 T1 ⟨true,true,false,false⟩ := by
  intro u m h
  have q := sweepT11100k13 m h
  simp [exT11100k13] at q

private def lineT11100k13 : List Row := [⟨T1,⟨true,true,false,false⟩,gateT11100,exT11100k13⟩]

private theorem rowT11100k13 : Report 13 lineT11100k13 172 0 :=
  one (f:=gateT11100) (ex:=exT11100k13) completeT11100k13 countT11100k13 (by decide)

private theorem completeT11101k13 : Closed 13 T1 ⟨true,true,false,true⟩ := by
  intro u m h
  have q := sweepT11101k13 m h
  simp [exT11101k13] at q

private def lineT11101k13 : List Row := [⟨T1,⟨true,true,false,true⟩,gateT11101,exT11101k13⟩]

private theorem rowT11101k13 : Report 13 lineT11101k13 37 0 :=
  one (f:=gateT11101) (ex:=exT11101k13) completeT11101k13 countT11101k13 (by decide)

private theorem completeT11111k13 : Closed 13 T1 ⟨true,true,true,true⟩ := by
  intro u m h
  have q := sweepT11111k13 m h
  simp [exT11111k13] at q

private def lineT11111k13 : List Row := [⟨T1,⟨true,true,true,true⟩,gateT11111,exT11111k13⟩]

private theorem rowT11111k13 : Report 13 lineT11111k13 22 0 :=
  one (f:=gateT11111) (ex:=exT11111k13) completeT11111k13 countT11111k13 (by decide)

def groupT1k13 := ((lineT10111k13 ++ (lineT11000k13 ++ lineT11001k13)) ++ (lineT11100k13 ++ (lineT11101k13 ++ lineT11111k13)))
theorem reportT1k13 : Report 13 groupT1k13 283 0 :=
  (join (join rowT10111k13 (join rowT11000k13 rowT11001k13)) (join rowT11100k13 (join rowT11101k13 rowT11111k13)))

private theorem completeT10111k17 : Closed 17 T1 ⟨false,true,true,true⟩ := by
  intro u m h
  have q := sweepT10111k17 m h
  simp [exT10111k17] at q

private def lineT10111k17 : List Row := [⟨T1,⟨false,true,true,true⟩,gateT10111,exT10111k17⟩]

private theorem rowT10111k17 : Report 17 lineT10111k17 9 0 :=
  one (f:=gateT10111) (ex:=exT10111k17) completeT10111k17 countT10111k17 (by decide)

private theorem completeT11000k17 : Closed 17 T1 ⟨true,false,false,false⟩ := by
  intro u m h
  have q := sweepT11000k17 m h
  simp [exT11000k17] at q

private def lineT11000k17 : List Row := [⟨T1,⟨true,false,false,false⟩,gateT11000,exT11000k17⟩]

private theorem rowT11000k17 : Report 17 lineT11000k17 194 0 :=
  one (f:=gateT11000) (ex:=exT11000k17) completeT11000k17 countT11000k17 (by decide)

private theorem completeT11001k17 : Closed 17 T1 ⟨true,false,false,true⟩ := by
  intro u m h
  have q := sweepT11001k17 m h
  simp [exT11001k17] at q

private def lineT11001k17 : List Row := [⟨T1,⟨true,false,false,true⟩,gateT11001,exT11001k17⟩]

private theorem rowT11001k17 : Report 17 lineT11001k17 15 0 :=
  one (f:=gateT11001) (ex:=exT11001k17) completeT11001k17 countT11001k17 (by decide)

private theorem completeT11100k17 : Closed 17 T1 ⟨true,true,false,false⟩ := by
  intro u m h
  have q := sweepT11100k17 m h
  simp [exT11100k17] at q

private def lineT11100k17 : List Row := [⟨T1,⟨true,true,false,false⟩,gateT11100,exT11100k17⟩]

private theorem rowT11100k17 : Report 17 lineT11100k17 540 0 :=
  one (f:=gateT11100) (ex:=exT11100k17) completeT11100k17 countT11100k17 (by decide)

private theorem completeT11101k17 : Closed 17 T1 ⟨true,true,false,true⟩ := by
  intro u m h
  have q := sweepT11101k17 m h
  simp [exT11101k17] at q

private def lineT11101k17 : List Row := [⟨T1,⟨true,true,false,true⟩,gateT11101,exT11101k17⟩]

private theorem rowT11101k17 : Report 17 lineT11101k17 134 0 :=
  one (f:=gateT11101) (ex:=exT11101k17) completeT11101k17 countT11101k17 (by decide)

private theorem completeT11111k17 : Closed 17 T1 ⟨true,true,true,true⟩ := by
  intro u m h
  have q := sweepT11111k17 m h
  simp [exT11111k17] at q

private def lineT11111k17 : List Row := [⟨T1,⟨true,true,true,true⟩,gateT11111,exT11111k17⟩]

private theorem rowT11111k17 : Report 17 lineT11111k17 83 0 :=
  one (f:=gateT11111) (ex:=exT11111k17) completeT11111k17 countT11111k17 (by decide)

def groupT1k17 := ((lineT10111k17 ++ (lineT11000k17 ++ lineT11001k17)) ++ (lineT11100k17 ++ (lineT11101k17 ++ lineT11111k17)))
theorem reportT1k17 : Report 17 groupT1k17 975 0 :=
  (join (join rowT10111k17 (join rowT11000k17 rowT11001k17)) (join rowT11100k17 (join rowT11101k17 rowT11111k17)))

#print axioms reportT1k17
end Gate66
