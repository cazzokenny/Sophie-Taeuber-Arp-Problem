import Plus.Gate66Ledger
import Plus.Gate66RunT50000
import Plus.Gate66RunT50010
import Plus.Gate66RunT51000
import Plus.Gate66RunT51010
import Plus.Gate66RunT51011
import Plus.Gate66RunT51110
import Plus.Gate66RunT51111
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private theorem completeT50000k10 : Closed 10 T5 ⟨false,false,false,false⟩ := by
  intro u m h
  have q := sweepT50000k10 m h
  simp [exT50000k10] at q

private def lineT50000k10 : List Row := [⟨T5,⟨false,false,false,false⟩,gateT50000,exT50000k10⟩]

private theorem rowT50000k10 : Report 10 lineT50000k10 7 0 :=
  one (f:=gateT50000) (ex:=exT50000k10) completeT50000k10 countT50000k10 (by decide)

private theorem completeT50010k10 : Closed 10 T5 ⟨false,false,true,false⟩ := by
  intro u m h
  have q := sweepT50010k10 m h
  simp [exT50010k10] at q

private def lineT50010k10 : List Row := [⟨T5,⟨false,false,true,false⟩,gateT50010,exT50010k10⟩]

private theorem rowT50010k10 : Report 10 lineT50010k10 2 0 :=
  one (f:=gateT50010) (ex:=exT50010k10) completeT50010k10 countT50010k10 (by decide)

private theorem completeT51000k10 : Closed 10 T5 ⟨true,false,false,false⟩ := by
  intro u m h
  have q := sweepT51000k10 m h
  simp [exT51000k10] at q

private def lineT51000k10 : List Row := [⟨T5,⟨true,false,false,false⟩,gateT51000,exT51000k10⟩]

private theorem rowT51000k10 : Report 10 lineT51000k10 13 0 :=
  one (f:=gateT51000) (ex:=exT51000k10) completeT51000k10 countT51000k10 (by decide)

private theorem completeT51010k10 : Closed 10 T5 ⟨true,false,true,false⟩ := by
  intro u m h
  have q := sweepT51010k10 m h
  simp [exT51010k10] at q

private def lineT51010k10 : List Row := [⟨T5,⟨true,false,true,false⟩,gateT51010,exT51010k10⟩]

private theorem rowT51010k10 : Report 10 lineT51010k10 38 0 :=
  one (f:=gateT51010) (ex:=exT51010k10) completeT51010k10 countT51010k10 (by decide)

private theorem completeT51011k10 : Closed 10 T5 ⟨true,false,true,true⟩ := by
  intro u m h
  have q := sweepT51011k10 m h
  simp [exT51011k10] at q

private def lineT51011k10 : List Row := [⟨T5,⟨true,false,true,true⟩,gateT51011,exT51011k10⟩]

private theorem rowT51011k10 : Report 10 lineT51011k10 2 0 :=
  one (f:=gateT51011) (ex:=exT51011k10) completeT51011k10 countT51011k10 (by decide)

private theorem completeT51110k10 : Closed 10 T5 ⟨true,true,true,false⟩ := by
  intro u m h
  have q := sweepT51110k10 m h
  simp [exT51110k10] at q

private def lineT51110k10 : List Row := [⟨T5,⟨true,true,true,false⟩,gateT51110,exT51110k10⟩]

private theorem rowT51110k10 : Report 10 lineT51110k10 13 0 :=
  one (f:=gateT51110) (ex:=exT51110k10) completeT51110k10 countT51110k10 (by decide)

private theorem completeT51111k10 : Closed 10 T5 ⟨true,true,true,true⟩ := by
  intro u m h
  have q := sweepT51111k10 m h
  simp [exT51111k10] at q

private def lineT51111k10 : List Row := [⟨T5,⟨true,true,true,true⟩,gateT51111,exT51111k10⟩]

private theorem rowT51111k10 : Report 10 lineT51111k10 7 0 :=
  one (f:=gateT51111) (ex:=exT51111k10) completeT51111k10 countT51111k10 (by decide)

def groupT5k10 := ((lineT50000k10 ++ (lineT50010k10 ++ lineT51000k10)) ++ ((lineT51010k10 ++ lineT51011k10) ++ (lineT51110k10 ++ lineT51111k10)))
theorem reportT5k10 : Report 10 groupT5k10 82 0 :=
  (join (join rowT50000k10 (join rowT50010k10 rowT51000k10)) (join (join rowT51010k10 rowT51011k10) (join rowT51110k10 rowT51111k10)))

private theorem completeT50000k11 : Closed 11 T5 ⟨false,false,false,false⟩ := by
  intro u m h
  have q := sweepT50000k11 m h
  simp [exT50000k11] at q

private def lineT50000k11 : List Row := [⟨T5,⟨false,false,false,false⟩,gateT50000,exT50000k11⟩]

private theorem rowT50000k11 : Report 11 lineT50000k11 13 0 :=
  one (f:=gateT50000) (ex:=exT50000k11) completeT50000k11 countT50000k11 (by decide)

private theorem completeT50010k11 : Closed 11 T5 ⟨false,false,true,false⟩ := by
  intro u m h
  have q := sweepT50010k11 m h
  simp [exT50010k11] at q

private def lineT50010k11 : List Row := [⟨T5,⟨false,false,true,false⟩,gateT50010,exT50010k11⟩]

private theorem rowT50010k11 : Report 11 lineT50010k11 4 0 :=
  one (f:=gateT50010) (ex:=exT50010k11) completeT50010k11 countT50010k11 (by decide)

private theorem completeT51000k11 : Closed 11 T5 ⟨true,false,false,false⟩ := by
  intro u m h
  have q := sweepT51000k11 m h
  simp [exT51000k11] at q

private def lineT51000k11 : List Row := [⟨T5,⟨true,false,false,false⟩,gateT51000,exT51000k11⟩]

private theorem rowT51000k11 : Report 11 lineT51000k11 19 0 :=
  one (f:=gateT51000) (ex:=exT51000k11) completeT51000k11 countT51000k11 (by decide)

private theorem completeT51010k11 : Closed 11 T5 ⟨true,false,true,false⟩ := by
  intro u m h
  have q := sweepT51010k11 m h
  simp [exT51010k11] at q

private def lineT51010k11 : List Row := [⟨T5,⟨true,false,true,false⟩,gateT51010,exT51010k11⟩]

private theorem rowT51010k11 : Report 11 lineT51010k11 65 0 :=
  one (f:=gateT51010) (ex:=exT51010k11) completeT51010k11 countT51010k11 (by decide)

private theorem completeT51011k11 : Closed 11 T5 ⟨true,false,true,true⟩ := by
  intro u m h
  have q := sweepT51011k11 m h
  simp [exT51011k11] at q

private def lineT51011k11 : List Row := [⟨T5,⟨true,false,true,true⟩,gateT51011,exT51011k11⟩]

private theorem rowT51011k11 : Report 11 lineT51011k11 4 0 :=
  one (f:=gateT51011) (ex:=exT51011k11) completeT51011k11 countT51011k11 (by decide)

private theorem completeT51110k11 : Closed 11 T5 ⟨true,true,true,false⟩ := by
  intro u m h
  have q := sweepT51110k11 m h
  simp [exT51110k11] at q

private def lineT51110k11 : List Row := [⟨T5,⟨true,true,true,false⟩,gateT51110,exT51110k11⟩]

private theorem rowT51110k11 : Report 11 lineT51110k11 19 0 :=
  one (f:=gateT51110) (ex:=exT51110k11) completeT51110k11 countT51110k11 (by decide)

private theorem completeT51111k11 : Closed 11 T5 ⟨true,true,true,true⟩ := by
  intro u m h
  have q := sweepT51111k11 m h
  simp [exT51111k11] at q

private def lineT51111k11 : List Row := [⟨T5,⟨true,true,true,true⟩,gateT51111,exT51111k11⟩]

private theorem rowT51111k11 : Report 11 lineT51111k11 11 0 :=
  one (f:=gateT51111) (ex:=exT51111k11) completeT51111k11 countT51111k11 (by decide)

def groupT5k11 := ((lineT50000k11 ++ (lineT50010k11 ++ lineT51000k11)) ++ ((lineT51010k11 ++ lineT51011k11) ++ (lineT51110k11 ++ lineT51111k11)))
theorem reportT5k11 : Report 11 groupT5k11 135 0 :=
  (join (join rowT50000k11 (join rowT50010k11 rowT51000k11)) (join (join rowT51010k11 rowT51011k11) (join rowT51110k11 rowT51111k11)))

private theorem completeT50000k13 : Closed 13 T5 ⟨false,false,false,false⟩ := by
  intro u m h
  have q := sweepT50000k13 m h
  simp [exT50000k13] at q

private def lineT50000k13 : List Row := [⟨T5,⟨false,false,false,false⟩,gateT50000,exT50000k13⟩]

private theorem rowT50000k13 : Report 13 lineT50000k13 33 0 :=
  one (f:=gateT50000) (ex:=exT50000k13) completeT50000k13 countT50000k13 (by decide)

private theorem completeT50010k13 : Closed 13 T5 ⟨false,false,true,false⟩ := by
  intro u m h
  have q := sweepT50010k13 m h
  simp [exT50010k13] at q

private def lineT50010k13 : List Row := [⟨T5,⟨false,false,true,false⟩,gateT50010,exT50010k13⟩]

private theorem rowT50010k13 : Report 13 lineT50010k13 11 0 :=
  one (f:=gateT50010) (ex:=exT50010k13) completeT50010k13 countT50010k13 (by decide)

private theorem completeT51000k13 : Closed 13 T5 ⟨true,false,false,false⟩ := by
  intro u m h
  have q := sweepT51000k13 m h
  simp [exT51000k13] at q

private def lineT51000k13 : List Row := [⟨T5,⟨true,false,false,false⟩,gateT51000,exT51000k13⟩]

private theorem rowT51000k13 : Report 13 lineT51000k13 46 0 :=
  one (f:=gateT51000) (ex:=exT51000k13) completeT51000k13 countT51000k13 (by decide)

private theorem completeT51010k13 : Closed 13 T5 ⟨true,false,true,false⟩ := by
  intro u m h
  have q := sweepT51010k13 m h
  simp [exT51010k13] at q

private def lineT51010k13 : List Row := [⟨T5,⟨true,false,true,false⟩,gateT51010,exT51010k13⟩]

private theorem rowT51010k13 : Report 13 lineT51010k13 141 0 :=
  one (f:=gateT51010) (ex:=exT51010k13) completeT51010k13 countT51010k13 (by decide)

private theorem completeT51011k13 : Closed 13 T5 ⟨true,false,true,true⟩ := by
  intro u m h
  have q := sweepT51011k13 m h
  simp [exT51011k13] at q

private def lineT51011k13 : List Row := [⟨T5,⟨true,false,true,true⟩,gateT51011,exT51011k13⟩]

private theorem rowT51011k13 : Report 13 lineT51011k13 10 0 :=
  one (f:=gateT51011) (ex:=exT51011k13) completeT51011k13 countT51011k13 (by decide)

private theorem completeT51110k13 : Closed 13 T5 ⟨true,true,true,false⟩ := by
  intro u m h
  have q := sweepT51110k13 m h
  simp [exT51110k13] at q

private def lineT51110k13 : List Row := [⟨T5,⟨true,true,true,false⟩,gateT51110,exT51110k13⟩]

private theorem rowT51110k13 : Report 13 lineT51110k13 43 0 :=
  one (f:=gateT51110) (ex:=exT51110k13) completeT51110k13 countT51110k13 (by decide)

private theorem completeT51111k13 : Closed 13 T5 ⟨true,true,true,true⟩ := by
  intro u m h
  have q := sweepT51111k13 m h
  simp [exT51111k13] at q

private def lineT51111k13 : List Row := [⟨T5,⟨true,true,true,true⟩,gateT51111,exT51111k13⟩]

private theorem rowT51111k13 : Report 13 lineT51111k13 30 0 :=
  one (f:=gateT51111) (ex:=exT51111k13) completeT51111k13 countT51111k13 (by decide)

def groupT5k13 := ((lineT50000k13 ++ (lineT50010k13 ++ lineT51000k13)) ++ ((lineT51010k13 ++ lineT51011k13) ++ (lineT51110k13 ++ lineT51111k13)))
theorem reportT5k13 : Report 13 groupT5k13 314 0 :=
  (join (join rowT50000k13 (join rowT50010k13 rowT51000k13)) (join (join rowT51010k13 rowT51011k13) (join rowT51110k13 rowT51111k13)))

private theorem completeT50000k17 : Closed 17 T5 ⟨false,false,false,false⟩ := by
  intro u m h
  have q := sweepT50000k17 m h
  simp [exT50000k17] at q

private def lineT50000k17 : List Row := [⟨T5,⟨false,false,false,false⟩,gateT50000,exT50000k17⟩]

private theorem rowT50000k17 : Report 17 lineT50000k17 111 0 :=
  one (f:=gateT50000) (ex:=exT50000k17) completeT50000k17 countT50000k17 (by decide)

private theorem completeT50010k17 : Closed 17 T5 ⟨false,false,true,false⟩ := by
  intro u m h
  have q := sweepT50010k17 m h
  simp [exT50010k17] at q

private def lineT50010k17 : List Row := [⟨T5,⟨false,false,true,false⟩,gateT50010,exT50010k17⟩]

private theorem rowT50010k17 : Report 17 lineT50010k17 44 0 :=
  one (f:=gateT50010) (ex:=exT50010k17) completeT50010k17 countT50010k17 (by decide)

private theorem completeT51000k17 : Closed 17 T5 ⟨true,false,false,false⟩ := by
  intro u m h
  have q := sweepT51000k17 m h
  simp [exT51000k17] at q

private def lineT51000k17 : List Row := [⟨T5,⟨true,false,false,false⟩,gateT51000,exT51000k17⟩]

private theorem rowT51000k17 : Report 17 lineT51000k17 167 0 :=
  one (f:=gateT51000) (ex:=exT51000k17) completeT51000k17 countT51000k17 (by decide)

private theorem completeT51010k17 : Closed 17 T5 ⟨true,false,true,false⟩ := by
  intro u m h
  have q := sweepT51010k17 m h
  simp [exT51010k17] at q

private def lineT51010k17 : List Row := [⟨T5,⟨true,false,true,false⟩,gateT51010,exT51010k17⟩]

private theorem rowT51010k17 : Report 17 lineT51010k17 474 0 :=
  one (f:=gateT51010) (ex:=exT51010k17) completeT51010k17 countT51010k17 (by decide)

private theorem completeT51011k17 : Closed 17 T5 ⟨true,false,true,true⟩ := by
  intro u m h
  have q := sweepT51011k17 m h
  simp [exT51011k17] at q

private def lineT51011k17 : List Row := [⟨T5,⟨true,false,true,true⟩,gateT51011,exT51011k17⟩]

private theorem rowT51011k17 : Report 17 lineT51011k17 43 0 :=
  one (f:=gateT51011) (ex:=exT51011k17) completeT51011k17 countT51011k17 (by decide)

private theorem completeT51110k17 : Closed 17 T5 ⟨true,true,true,false⟩ := by
  intro u m h
  have q := sweepT51110k17 m h
  simp [exT51110k17] at q

private def lineT51110k17 : List Row := [⟨T5,⟨true,true,true,false⟩,gateT51110,exT51110k17⟩]

private theorem rowT51110k17 : Report 17 lineT51110k17 162 0 :=
  one (f:=gateT51110) (ex:=exT51110k17) completeT51110k17 countT51110k17 (by decide)

private theorem completeT51111k17 : Closed 17 T5 ⟨true,true,true,true⟩ := by
  intro u m h
  have q := sweepT51111k17 m h
  simp [exT51111k17] at q

private def lineT51111k17 : List Row := [⟨T5,⟨true,true,true,true⟩,gateT51111,exT51111k17⟩]

private theorem rowT51111k17 : Report 17 lineT51111k17 100 0 :=
  one (f:=gateT51111) (ex:=exT51111k17) completeT51111k17 countT51111k17 (by decide)

def groupT5k17 := ((lineT50000k17 ++ (lineT50010k17 ++ lineT51000k17)) ++ ((lineT51010k17 ++ lineT51011k17) ++ (lineT51110k17 ++ lineT51111k17)))
theorem reportT5k17 : Report 17 groupT5k17 1101 0 :=
  (join (join rowT50000k17 (join rowT50010k17 rowT51000k17)) (join (join rowT51010k17 rowT51011k17) (join rowT51110k17 rowT51111k17)))

#print axioms reportT5k17
end Gate66
