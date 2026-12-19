import Plus.Gate66Ledger
import Plus.Gate66RunP20000
import Plus.Gate66RunP20001
import Plus.Gate66RunP20100
import Plus.Gate66RunP20101
import Plus.Gate66RunP21000
import Plus.Gate66RunP21001
import Plus.Gate66RunP21010
import Plus.Gate66RunP21011
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private theorem completeP20000k10 : Closed 10 P2 ⟨false,false,false,false⟩ := by
  intro u m h
  have q := sweepP20000k10 m h
  simp [exP20000k10] at q

private def lineP20000k10 : List Row := [⟨P2,⟨false,false,false,false⟩,gateP20000,exP20000k10⟩]

private theorem rowP20000k10 : Report 10 lineP20000k10 10 0 :=
  one (f:=gateP20000) (ex:=exP20000k10) completeP20000k10 countP20000k10 (by decide)

private theorem completeP20001k10 : Closed 10 P2 ⟨false,false,false,true⟩ := by
  intro u m h
  have q := sweepP20001k10 m h
  simp [exP20001k10] at q

private def lineP20001k10 : List Row := [⟨P2,⟨false,false,false,true⟩,gateP20001,exP20001k10⟩]

private theorem rowP20001k10 : Report 10 lineP20001k10 3 0 :=
  one (f:=gateP20001) (ex:=exP20001k10) completeP20001k10 countP20001k10 (by decide)

private theorem completeP20100k10 : Closed 10 P2 ⟨false,true,false,false⟩ := by
  intro u m h
  have q := sweepP20100k10 m h
  simp [exP20100k10] at q

private def lineP20100k10 : List Row := [⟨P2,⟨false,true,false,false⟩,gateP20100,exP20100k10⟩]

private theorem rowP20100k10 : Report 10 lineP20100k10 2 0 :=
  one (f:=gateP20100) (ex:=exP20100k10) completeP20100k10 countP20100k10 (by decide)

private theorem completeP20101k10 : Closed 10 P2 ⟨false,true,false,true⟩ := by
  intro u m h
  have q := sweepP20101k10 m h
  simp [exP20101k10] at q

private def lineP20101k10 : List Row := [⟨P2,⟨false,true,false,true⟩,gateP20101,exP20101k10⟩]

private theorem rowP20101k10 : Report 10 lineP20101k10 1 0 :=
  one (f:=gateP20101) (ex:=exP20101k10) completeP20101k10 countP20101k10 (by decide)

private theorem completeP21000k10 : Closed 10 P2 ⟨true,false,false,false⟩ := by
  intro u m h
  have q := sweepP21000k10 m h
  simp [exP21000k10] at q

private def lineP21000k10 : List Row := [⟨P2,⟨true,false,false,false⟩,gateP21000,exP21000k10⟩]

private theorem rowP21000k10 : Report 10 lineP21000k10 41 0 :=
  one (f:=gateP21000) (ex:=exP21000k10) completeP21000k10 countP21000k10 (by decide)

private theorem completeP21001k10 : Closed 10 P2 ⟨true,false,false,true⟩ := by
  intro u m h
  have q := sweepP21001k10 m h
  simp [exP21001k10] at q

private def lineP21001k10 : List Row := [⟨P2,⟨true,false,false,true⟩,gateP21001,exP21001k10⟩]

private theorem rowP21001k10 : Report 10 lineP21001k10 27 0 :=
  one (f:=gateP21001) (ex:=exP21001k10) completeP21001k10 countP21001k10 (by decide)

private theorem completeP21010k10 : Closed 10 P2 ⟨true,false,true,false⟩ := by
  intro u m h
  have q := sweepP21010k10 m h
  simp [exP21010k10] at q

private def lineP21010k10 : List Row := [⟨P2,⟨true,false,true,false⟩,gateP21010,exP21010k10⟩]

private theorem rowP21010k10 : Report 10 lineP21010k10 2 0 :=
  one (f:=gateP21010) (ex:=exP21010k10) completeP21010k10 countP21010k10 (by decide)

private theorem completeP21011k10 : Closed 10 P2 ⟨true,false,true,true⟩ := by
  intro u m h
  have q := sweepP21011k10 m h
  simp [exP21011k10] at q

private def lineP21011k10 : List Row := [⟨P2,⟨true,false,true,true⟩,gateP21011,exP21011k10⟩]

private theorem rowP21011k10 : Report 10 lineP21011k10 9 0 :=
  one (f:=gateP21011) (ex:=exP21011k10) completeP21011k10 countP21011k10 (by decide)

def groupP2k10 := (((lineP20000k10 ++ lineP20001k10) ++ (lineP20100k10 ++ lineP20101k10)) ++ ((lineP21000k10 ++ lineP21001k10) ++ (lineP21010k10 ++ lineP21011k10)))
theorem reportP2k10 : Report 10 groupP2k10 95 0 :=
  (join (join (join rowP20000k10 rowP20001k10) (join rowP20100k10 rowP20101k10)) (join (join rowP21000k10 rowP21001k10) (join rowP21010k10 rowP21011k10)))

private theorem completeP20000k11 : Closed 11 P2 ⟨false,false,false,false⟩ := by
  intro u m h
  have q := sweepP20000k11 m h
  simp [exP20000k11] at q

private def lineP20000k11 : List Row := [⟨P2,⟨false,false,false,false⟩,gateP20000,exP20000k11⟩]

private theorem rowP20000k11 : Report 11 lineP20000k11 17 0 :=
  one (f:=gateP20000) (ex:=exP20000k11) completeP20000k11 countP20000k11 (by decide)

private theorem completeP20001k11 : Closed 11 P2 ⟨false,false,false,true⟩ := by
  intro u m h
  have q := sweepP20001k11 m h
  simp [exP20001k11] at q

private def lineP20001k11 : List Row := [⟨P2,⟨false,false,false,true⟩,gateP20001,exP20001k11⟩]

private theorem rowP20001k11 : Report 11 lineP20001k11 10 0 :=
  one (f:=gateP20001) (ex:=exP20001k11) completeP20001k11 countP20001k11 (by decide)

private theorem completeP20100k11 : Closed 11 P2 ⟨false,true,false,false⟩ := by
  intro u m h
  have q := sweepP20100k11 m h
  simp [exP20100k11] at q

private def lineP20100k11 : List Row := [⟨P2,⟨false,true,false,false⟩,gateP20100,exP20100k11⟩]

private theorem rowP20100k11 : Report 11 lineP20100k11 3 0 :=
  one (f:=gateP20100) (ex:=exP20100k11) completeP20100k11 countP20100k11 (by decide)

private theorem completeP20101k11 : Closed 11 P2 ⟨false,true,false,true⟩ := by
  intro u m h
  have q := sweepP20101k11 m h
  simp [exP20101k11] at q

private def lineP20101k11 : List Row := [⟨P2,⟨false,true,false,true⟩,gateP20101,exP20101k11⟩]

private theorem rowP20101k11 : Report 11 lineP20101k11 2 0 :=
  one (f:=gateP20101) (ex:=exP20101k11) completeP20101k11 countP20101k11 (by decide)

private theorem completeP21000k11 : Closed 11 P2 ⟨true,false,false,false⟩ := by
  intro u m h
  have q := sweepP21000k11 m h
  simp [exP21000k11] at q

private def lineP21000k11 : List Row := [⟨P2,⟨true,false,false,false⟩,gateP21000,exP21000k11⟩]

private theorem rowP21000k11 : Report 11 lineP21000k11 73 0 :=
  one (f:=gateP21000) (ex:=exP21000k11) completeP21000k11 countP21000k11 (by decide)

private theorem completeP21001k11 : Closed 11 P2 ⟨true,false,false,true⟩ := by
  intro u m h
  have q := sweepP21001k11 m h
  simp [exP21001k11] at q

private def lineP21001k11 : List Row := [⟨P2,⟨true,false,false,true⟩,gateP21001,exP21001k11⟩]

private theorem rowP21001k11 : Report 11 lineP21001k11 41 0 :=
  one (f:=gateP21001) (ex:=exP21001k11) completeP21001k11 countP21001k11 (by decide)

private theorem completeP21010k11 : Closed 11 P2 ⟨true,false,true,false⟩ := by
  intro u m h
  have q := sweepP21010k11 m h
  simp [exP21010k11] at q

private def lineP21010k11 : List Row := [⟨P2,⟨true,false,true,false⟩,gateP21010,exP21010k11⟩]

private theorem rowP21010k11 : Report 11 lineP21010k11 4 0 :=
  one (f:=gateP21010) (ex:=exP21010k11) completeP21010k11 countP21010k11 (by decide)

private theorem completeP21011k11 : Closed 11 P2 ⟨true,false,true,true⟩ := by
  intro u m h
  have q := sweepP21011k11 m h
  simp [exP21011k11] at q

private def lineP21011k11 : List Row := [⟨P2,⟨true,false,true,true⟩,gateP21011,exP21011k11⟩]

private theorem rowP21011k11 : Report 11 lineP21011k11 20 0 :=
  one (f:=gateP21011) (ex:=exP21011k11) completeP21011k11 countP21011k11 (by decide)

def groupP2k11 := (((lineP20000k11 ++ lineP20001k11) ++ (lineP20100k11 ++ lineP20101k11)) ++ ((lineP21000k11 ++ lineP21001k11) ++ (lineP21010k11 ++ lineP21011k11)))
theorem reportP2k11 : Report 11 groupP2k11 170 0 :=
  (join (join (join rowP20000k11 rowP20001k11) (join rowP20100k11 rowP20101k11)) (join (join rowP21000k11 rowP21001k11) (join rowP21010k11 rowP21011k11)))

private theorem completeP20000k13 : Closed 13 P2 ⟨false,false,false,false⟩ := by
  intro u m h
  have q := sweepP20000k13 m h
  simp [exP20000k13] at q

private def lineP20000k13 : List Row := [⟨P2,⟨false,false,false,false⟩,gateP20000,exP20000k13⟩]

private theorem rowP20000k13 : Report 13 lineP20000k13 39 0 :=
  one (f:=gateP20000) (ex:=exP20000k13) completeP20000k13 countP20000k13 (by decide)

private theorem completeP20001k13 : Closed 13 P2 ⟨false,false,false,true⟩ := by
  intro u m h
  have q := sweepP20001k13 m h
  simp [exP20001k13] at q

private def lineP20001k13 : List Row := [⟨P2,⟨false,false,false,true⟩,gateP20001,exP20001k13⟩]

private theorem rowP20001k13 : Report 13 lineP20001k13 22 0 :=
  one (f:=gateP20001) (ex:=exP20001k13) completeP20001k13 countP20001k13 (by decide)

private theorem completeP20100k13 : Closed 13 P2 ⟨false,true,false,false⟩ := by
  intro u m h
  have q := sweepP20100k13 m h
  simp [exP20100k13] at q

private def lineP20100k13 : List Row := [⟨P2,⟨false,true,false,false⟩,gateP20100,exP20100k13⟩]

private theorem rowP20100k13 : Report 13 lineP20100k13 11 0 :=
  one (f:=gateP20100) (ex:=exP20100k13) completeP20100k13 countP20100k13 (by decide)

private theorem completeP20101k13 : Closed 13 P2 ⟨false,true,false,true⟩ := by
  intro u m h
  have q := sweepP20101k13 m h
  simp [exP20101k13] at q

private def lineP20101k13 : List Row := [⟨P2,⟨false,true,false,true⟩,gateP20101,exP20101k13⟩]

private theorem rowP20101k13 : Report 13 lineP20101k13 7 0 :=
  one (f:=gateP20101) (ex:=exP20101k13) completeP20101k13 countP20101k13 (by decide)

private theorem completeP21000k13 : Closed 13 P2 ⟨true,false,false,false⟩ := by
  intro u m h
  have q := sweepP21000k13 m h
  simp [exP21000k13] at q

private def lineP21000k13 : List Row := [⟨P2,⟨true,false,false,false⟩,gateP21000,exP21000k13⟩]

private theorem rowP21000k13 : Report 13 lineP21000k13 168 0 :=
  one (f:=gateP21000) (ex:=exP21000k13) completeP21000k13 countP21000k13 (by decide)

private theorem completeP21001k13 : Closed 13 P2 ⟨true,false,false,true⟩ := by
  intro u m h
  have q := sweepP21001k13 m h
  simp [exP21001k13] at q

private def lineP21001k13 : List Row := [⟨P2,⟨true,false,false,true⟩,gateP21001,exP21001k13⟩]

private theorem rowP21001k13 : Report 13 lineP21001k13 96 0 :=
  one (f:=gateP21001) (ex:=exP21001k13) completeP21001k13 countP21001k13 (by decide)

private theorem completeP21010k13 : Closed 13 P2 ⟨true,false,true,false⟩ := by
  intro u m h
  have q := sweepP21010k13 m h
  simp [exP21010k13] at q

private def lineP21010k13 : List Row := [⟨P2,⟨true,false,true,false⟩,gateP21010,exP21010k13⟩]

private theorem rowP21010k13 : Report 13 lineP21010k13 12 0 :=
  one (f:=gateP21010) (ex:=exP21010k13) completeP21010k13 countP21010k13 (by decide)

private theorem completeP21011k13 : Closed 13 P2 ⟨true,false,true,true⟩ := by
  intro u m h
  have q := sweepP21011k13 m h
  simp [exP21011k13] at q

private def lineP21011k13 : List Row := [⟨P2,⟨true,false,true,true⟩,gateP21011,exP21011k13⟩]

private theorem rowP21011k13 : Report 13 lineP21011k13 49 0 :=
  one (f:=gateP21011) (ex:=exP21011k13) completeP21011k13 countP21011k13 (by decide)

def groupP2k13 := (((lineP20000k13 ++ lineP20001k13) ++ (lineP20100k13 ++ lineP20101k13)) ++ ((lineP21000k13 ++ lineP21001k13) ++ (lineP21010k13 ++ lineP21011k13)))
theorem reportP2k13 : Report 13 groupP2k13 404 0 :=
  (join (join (join rowP20000k13 rowP20001k13) (join rowP20100k13 rowP20101k13)) (join (join rowP21000k13 rowP21001k13) (join rowP21010k13 rowP21011k13)))

private theorem completeP20000k17 : Closed 17 P2 ⟨false,false,false,false⟩ := by
  intro u m h
  have q := sweepP20000k17 m h
  simp [exP20000k17] at q

private def lineP20000k17 : List Row := [⟨P2,⟨false,false,false,false⟩,gateP20000,exP20000k17⟩]

private theorem rowP20000k17 : Report 17 lineP20000k17 144 0 :=
  one (f:=gateP20000) (ex:=exP20000k17) completeP20000k17 countP20000k17 (by decide)

private theorem completeP20001k17 : Closed 17 P2 ⟨false,false,false,true⟩ := by
  intro u m h
  have q := sweepP20001k17 m h
  simp [exP20001k17] at q

private def lineP20001k17 : List Row := [⟨P2,⟨false,false,false,true⟩,gateP20001,exP20001k17⟩]

private theorem rowP20001k17 : Report 17 lineP20001k17 92 0 :=
  one (f:=gateP20001) (ex:=exP20001k17) completeP20001k17 countP20001k17 (by decide)

private theorem completeP20100k17 : Closed 17 P2 ⟨false,true,false,false⟩ := by
  intro u m h
  have q := sweepP20100k17 m h
  simp [exP20100k17] at q

private def lineP20100k17 : List Row := [⟨P2,⟨false,true,false,false⟩,gateP20100,exP20100k17⟩]

private theorem rowP20100k17 : Report 17 lineP20100k17 40 0 :=
  one (f:=gateP20100) (ex:=exP20100k17) completeP20100k17 countP20100k17 (by decide)

private theorem completeP20101k17 : Closed 17 P2 ⟨false,true,false,true⟩ := by
  intro u m h
  have q := sweepP20101k17 m h
  simp [exP20101k17] at q

private def lineP20101k17 : List Row := [⟨P2,⟨false,true,false,true⟩,gateP20101,exP20101k17⟩]

private theorem rowP20101k17 : Report 17 lineP20101k17 34 0 :=
  one (f:=gateP20101) (ex:=exP20101k17) completeP20101k17 countP20101k17 (by decide)

private theorem completeP21000k17 : Closed 17 P2 ⟨true,false,false,false⟩ := by
  intro u m h
  have q := sweepP21000k17 m h
  simp [exP21000k17] at q

private def lineP21000k17 : List Row := [⟨P2,⟨true,false,false,false⟩,gateP21000,exP21000k17⟩]

private theorem rowP21000k17 : Report 17 lineP21000k17 547 0 :=
  one (f:=gateP21000) (ex:=exP21000k17) completeP21000k17 countP21000k17 (by decide)

private theorem completeP21001k17 : Closed 17 P2 ⟨true,false,false,true⟩ := by
  intro u m h
  have q := sweepP21001k17 m h
  simp [exP21001k17] at q

private def lineP21001k17 : List Row := [⟨P2,⟨true,false,false,true⟩,gateP21001,exP21001k17⟩]

private theorem rowP21001k17 : Report 17 lineP21001k17 321 0 :=
  one (f:=gateP21001) (ex:=exP21001k17) completeP21001k17 countP21001k17 (by decide)

private theorem completeP21010k17 : Closed 17 P2 ⟨true,false,true,false⟩ := by
  intro u m h
  have q := sweepP21010k17 m h
  simp [exP21010k17] at q

private def lineP21010k17 : List Row := [⟨P2,⟨true,false,true,false⟩,gateP21010,exP21010k17⟩]

private theorem rowP21010k17 : Report 17 lineP21010k17 61 0 :=
  one (f:=gateP21010) (ex:=exP21010k17) completeP21010k17 countP21010k17 (by decide)

private theorem completeP21011k17 : Closed 17 P2 ⟨true,false,true,true⟩ := by
  intro u m h
  have q := sweepP21011k17 m h
  simp [exP21011k17] at q

private def lineP21011k17 : List Row := [⟨P2,⟨true,false,true,true⟩,gateP21011,exP21011k17⟩]

private theorem rowP21011k17 : Report 17 lineP21011k17 192 0 :=
  one (f:=gateP21011) (ex:=exP21011k17) completeP21011k17 countP21011k17 (by decide)

def groupP2k17 := (((lineP20000k17 ++ lineP20001k17) ++ (lineP20100k17 ++ lineP20101k17)) ++ ((lineP21000k17 ++ lineP21001k17) ++ (lineP21010k17 ++ lineP21011k17)))
theorem reportP2k17 : Report 17 groupP2k17 1431 0 :=
  (join (join (join rowP20000k17 rowP20001k17) (join rowP20100k17 rowP20101k17)) (join (join rowP21000k17 rowP21001k17) (join rowP21010k17 rowP21011k17)))

#print axioms reportP2k17
end Gate66
