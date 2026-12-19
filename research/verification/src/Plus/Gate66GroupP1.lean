import Plus.Gate66Ledger
import Plus.Gate66RunP10101
import Plus.Gate66RareP11000
import Plus.Gate66RunP11010
import Plus.Gate66RunP11100
import Plus.Gate66RareP11101
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private theorem completeP10101k10 : Closed 10 P1 ⟨false,true,false,true⟩ := by
  intro u m h
  have q := sweepP10101k10 m h
  simp [exP10101k10] at q

private def lineP10101k10 : List Row := [⟨P1,⟨false,true,false,true⟩,gateP10101,exP10101k10⟩]

private theorem rowP10101k10 : Report 10 lineP10101k10 3 0 :=
  one (f:=gateP10101) (ex:=exP10101k10) completeP10101k10 countP10101k10 (by decide)

private theorem completeP11000k10 : Closed 10 P1 ⟨true,false,false,false⟩ := by
  intro u m h
  have q := sweepP11000k10 m h
  simp [exP11000k10] at q

private def lineP11000k10 : List Row := [⟨P1,⟨true,false,false,false⟩,gateP11000,exP11000k10⟩]

private theorem rowP11000k10 : Report 10 lineP11000k10 12 0 :=
  one (f:=gateP11000) (ex:=exP11000k10) completeP11000k10 countP11000k10 (by decide)

private theorem completeP11010k10 : Closed 10 P1 ⟨true,false,true,false⟩ := by
  intro u m h
  have q := sweepP11010k10 m h
  simp [exP11010k10] at q

private def lineP11010k10 : List Row := [⟨P1,⟨true,false,true,false⟩,gateP11010,exP11010k10⟩]

private theorem rowP11010k10 : Report 10 lineP11010k10 3 0 :=
  one (f:=gateP11010) (ex:=exP11010k10) completeP11010k10 countP11010k10 (by decide)

private theorem completeP11100k10 : Closed 10 P1 ⟨true,true,false,false⟩ := by
  intro u m h
  have q := sweepP11100k10 m h
  simp [exP11100k10] at q

private def lineP11100k10 : List Row := [⟨P1,⟨true,true,false,false⟩,gateP11100,exP11100k10⟩]

private theorem rowP11100k10 : Report 10 lineP11100k10 70 0 :=
  one (f:=gateP11100) (ex:=exP11100k10) completeP11100k10 countP11100k10 (by decide)

private theorem completeP11101k10 : Closed 10 P1 ⟨true,true,false,true⟩ := by
  intro u m h
  have q := sweepP11101k10 m h
  simp [exP11101k10] at q

private def lineP11101k10 : List Row := [⟨P1,⟨true,true,false,true⟩,gateP11101,exP11101k10⟩]

private theorem rowP11101k10 : Report 10 lineP11101k10 12 0 :=
  one (f:=gateP11101) (ex:=exP11101k10) completeP11101k10 countP11101k10 (by decide)

def groupP1k10 := ((lineP10101k10 ++ lineP11000k10) ++ (lineP11010k10 ++ (lineP11100k10 ++ lineP11101k10)))
theorem reportP1k10 : Report 10 groupP1k10 100 0 :=
  (join (join rowP10101k10 rowP11000k10) (join rowP11010k10 (join rowP11100k10 rowP11101k10)))

private theorem completeP10101k11 : Closed 11 P1 ⟨false,true,false,true⟩ := by
  intro u m h
  have q := sweepP10101k11 m h
  simp [exP10101k11] at q

private def lineP10101k11 : List Row := [⟨P1,⟨false,true,false,true⟩,gateP10101,exP10101k11⟩]

private theorem rowP10101k11 : Report 11 lineP10101k11 7 0 :=
  one (f:=gateP10101) (ex:=exP10101k11) completeP10101k11 countP10101k11 (by decide)

private theorem completeP11000k11 : Closed 11 P1 ⟨true,false,false,false⟩ := by
  intro u m h
  have q := sweepP11000k11 m h
  simp [exP11000k11] at q

private def lineP11000k11 : List Row := [⟨P1,⟨true,false,false,false⟩,gateP11000,exP11000k11⟩]

private theorem rowP11000k11 : Report 11 lineP11000k11 33 0 :=
  one (f:=gateP11000) (ex:=exP11000k11) completeP11000k11 countP11000k11 (by decide)

private theorem completeP11010k11 : Closed 11 P1 ⟨true,false,true,false⟩ := by
  intro u m h
  have q := sweepP11010k11 m h
  simp [exP11010k11] at q

private def lineP11010k11 : List Row := [⟨P1,⟨true,false,true,false⟩,gateP11010,exP11010k11⟩]

private theorem rowP11010k11 : Report 11 lineP11010k11 7 0 :=
  one (f:=gateP11010) (ex:=exP11010k11) completeP11010k11 countP11010k11 (by decide)

private theorem completeP11100k11 : Closed 11 P1 ⟨true,true,false,false⟩ := by
  intro u m h
  have q := sweepP11100k11 m h
  simp [exP11100k11] at q

private def lineP11100k11 : List Row := [⟨P1,⟨true,true,false,false⟩,gateP11100,exP11100k11⟩]

private theorem rowP11100k11 : Report 11 lineP11100k11 126 0 :=
  one (f:=gateP11100) (ex:=exP11100k11) completeP11100k11 countP11100k11 (by decide)

private theorem completeP11101k11 : Closed 11 P1 ⟨true,true,false,true⟩ := by
  intro u m h
  have q := sweepP11101k11 m h
  simp [exP11101k11] at q

private def lineP11101k11 : List Row := [⟨P1,⟨true,true,false,true⟩,gateP11101,exP11101k11⟩]

private theorem rowP11101k11 : Report 11 lineP11101k11 33 0 :=
  one (f:=gateP11101) (ex:=exP11101k11) completeP11101k11 countP11101k11 (by decide)

def groupP1k11 := ((lineP10101k11 ++ lineP11000k11) ++ (lineP11010k11 ++ (lineP11100k11 ++ lineP11101k11)))
theorem reportP1k11 : Report 11 groupP1k11 206 0 :=
  (join (join rowP10101k11 rowP11000k11) (join rowP11010k11 (join rowP11100k11 rowP11101k11)))

private theorem completeP10101k13 : Closed 13 P1 ⟨false,true,false,true⟩ := by
  intro u m h
  have q := sweepP10101k13 m h
  simp [exP10101k13] at q

private def lineP10101k13 : List Row := [⟨P1,⟨false,true,false,true⟩,gateP10101,exP10101k13⟩]

private theorem rowP10101k13 : Report 13 lineP10101k13 21 0 :=
  one (f:=gateP10101) (ex:=exP10101k13) completeP10101k13 countP10101k13 (by decide)

private theorem completeP11000k13 : Closed 13 P1 ⟨true,false,false,false⟩ := by
  intro u m h
  have q := sweepP11000k13 m h
  simp [exP11000k13] at q

private def lineP11000k13 : List Row := [⟨P1,⟨true,false,false,false⟩,gateP11000,exP11000k13⟩]

private theorem rowP11000k13 : Report 13 lineP11000k13 70 0 :=
  one (f:=gateP11000) (ex:=exP11000k13) completeP11000k13 countP11000k13 (by decide)

private theorem completeP11010k13 : Closed 13 P1 ⟨true,false,true,false⟩ := by
  intro u m h
  have q := sweepP11010k13 m h
  simp [exP11010k13] at q

private def lineP11010k13 : List Row := [⟨P1,⟨true,false,true,false⟩,gateP11010,exP11010k13⟩]

private theorem rowP11010k13 : Report 13 lineP11010k13 21 0 :=
  one (f:=gateP11010) (ex:=exP11010k13) completeP11010k13 countP11010k13 (by decide)

private theorem completeP11100k13 : Closed 13 P1 ⟨true,true,false,false⟩ := by
  intro u m h
  have q := sweepP11100k13 m h
  simp [exP11100k13] at q

private def lineP11100k13 : List Row := [⟨P1,⟨true,true,false,false⟩,gateP11100,exP11100k13⟩]

private theorem rowP11100k13 : Report 13 lineP11100k13 250 0 :=
  one (f:=gateP11100) (ex:=exP11100k13) completeP11100k13 countP11100k13 (by decide)

private theorem completeP11101k13 : Closed 13 P1 ⟨true,true,false,true⟩ := by
  intro u m h
  have q := sweepP11101k13 m h
  simp [exP11101k13] at q

private def lineP11101k13 : List Row := [⟨P1,⟨true,true,false,true⟩,gateP11101,exP11101k13⟩]

private theorem rowP11101k13 : Report 13 lineP11101k13 70 0 :=
  one (f:=gateP11101) (ex:=exP11101k13) completeP11101k13 countP11101k13 (by decide)

def groupP1k13 := ((lineP10101k13 ++ lineP11000k13) ++ (lineP11010k13 ++ (lineP11100k13 ++ lineP11101k13)))
theorem reportP1k13 : Report 13 groupP1k13 432 0 :=
  (join (join rowP10101k13 rowP11000k13) (join rowP11010k13 (join rowP11100k13 rowP11101k13)))

private theorem completeP10101k17 : Closed 17 P1 ⟨false,true,false,true⟩ := by
  intro u m h
  have q := sweepP10101k17 m h
  simp [exP10101k17] at q

private def lineP10101k17 : List Row := [⟨P1,⟨false,true,false,true⟩,gateP10101,exP10101k17⟩]

private theorem rowP10101k17 : Report 17 lineP10101k17 79 0 :=
  one (f:=gateP10101) (ex:=exP10101k17) completeP10101k17 countP10101k17 (by decide)

private theorem completeP11000k17 : Closed 17 P1 ⟨true,false,false,false⟩ := by
  intro u m h
  have q := sweepP11000k17 m h
  exact lastP11000k17 q h

private def lineP11000k17 : List Row := [⟨P1,⟨true,false,false,false⟩,gateP11000,exP11000k17⟩]

private theorem rowP11000k17 : Report 17 lineP11000k17 263 1 :=
  one (f:=gateP11000) (ex:=exP11000k17) completeP11000k17 countP11000k17 (by decide)

private theorem completeP11010k17 : Closed 17 P1 ⟨true,false,true,false⟩ := by
  intro u m h
  have q := sweepP11010k17 m h
  simp [exP11010k17] at q

private def lineP11010k17 : List Row := [⟨P1,⟨true,false,true,false⟩,gateP11010,exP11010k17⟩]

private theorem rowP11010k17 : Report 17 lineP11010k17 79 0 :=
  one (f:=gateP11010) (ex:=exP11010k17) completeP11010k17 countP11010k17 (by decide)

private theorem completeP11100k17 : Closed 17 P1 ⟨true,true,false,false⟩ := by
  intro u m h
  have q := sweepP11100k17 m h
  simp [exP11100k17] at q

private def lineP11100k17 : List Row := [⟨P1,⟨true,true,false,false⟩,gateP11100,exP11100k17⟩]

private theorem rowP11100k17 : Report 17 lineP11100k17 861 0 :=
  one (f:=gateP11100) (ex:=exP11100k17) completeP11100k17 countP11100k17 (by decide)

private theorem completeP11101k17 : Closed 17 P1 ⟨true,true,false,true⟩ := by
  intro u m h
  have q := sweepP11101k17 m h
  exact lastP11101k17 q h

private def lineP11101k17 : List Row := [⟨P1,⟨true,true,false,true⟩,gateP11101,exP11101k17⟩]

private theorem rowP11101k17 : Report 17 lineP11101k17 263 1 :=
  one (f:=gateP11101) (ex:=exP11101k17) completeP11101k17 countP11101k17 (by decide)

def groupP1k17 := ((lineP10101k17 ++ lineP11000k17) ++ (lineP11010k17 ++ (lineP11100k17 ++ lineP11101k17)))
theorem reportP1k17 : Report 17 groupP1k17 1545 2 :=
  (join (join rowP10101k17 rowP11000k17) (join rowP11010k17 (join rowP11100k17 rowP11101k17)))

#print axioms reportP1k17
end Gate66
