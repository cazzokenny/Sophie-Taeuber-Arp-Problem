import Plus.Gate66Ledger
import Plus.Gate66RunT40000
import Plus.Gate66RunT40010
import Plus.Gate66RunT40100
import Plus.Gate66RunT40110
import Plus.Gate66RunT40111
import Plus.Gate66RunT41000
import Plus.Gate66RunT41010
import Plus.Gate66RunT41011
import Plus.Gate66RunT41100
import Plus.Gate66RunT41110
import Plus.Gate66RunT41111
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private theorem completeT40000k10 : Closed 10 T4 ⟨false,false,false,false⟩ := by
  intro u m h
  have q := sweepT40000k10 m h
  simp [exT40000k10] at q

private def lineT40000k10 : List Row := [⟨T4,⟨false,false,false,false⟩,gateT40000,exT40000k10⟩]

private theorem rowT40000k10 : Report 10 lineT40000k10 3 0 :=
  one (f:=gateT40000) (ex:=exT40000k10) completeT40000k10 countT40000k10 (by decide)

private theorem completeT40010k10 : Closed 10 T4 ⟨false,false,true,false⟩ := by
  intro u m h
  have q := sweepT40010k10 m h
  simp [exT40010k10] at q

private def lineT40010k10 : List Row := [⟨T4,⟨false,false,true,false⟩,gateT40010,exT40010k10⟩]

private theorem rowT40010k10 : Report 10 lineT40010k10 1 0 :=
  one (f:=gateT40010) (ex:=exT40010k10) completeT40010k10 countT40010k10 (by decide)

private theorem completeT40100k10 : Closed 10 T4 ⟨false,true,false,false⟩ := by
  intro u m h
  have q := sweepT40100k10 m h
  simp [exT40100k10] at q

private def lineT40100k10 : List Row := [⟨T4,⟨false,true,false,false⟩,gateT40100,exT40100k10⟩]

private theorem rowT40100k10 : Report 10 lineT40100k10 2 0 :=
  one (f:=gateT40100) (ex:=exT40100k10) completeT40100k10 countT40100k10 (by decide)

private theorem completeT40110k10 : Closed 10 T4 ⟨false,true,true,false⟩ := by
  intro u m h
  have q := sweepT40110k10 m h
  simp [exT40110k10] at q

private def lineT40110k10 : List Row := [⟨T4,⟨false,true,true,false⟩,gateT40110,exT40110k10⟩]

private theorem rowT40110k10 : Report 10 lineT40110k10 2 0 :=
  one (f:=gateT40110) (ex:=exT40110k10) completeT40110k10 countT40110k10 (by decide)

private theorem completeT40111k10 : Closed 10 T4 ⟨false,true,true,true⟩ := by
  intro u m h
  have q := sweepT40111k10 m h
  simp [exT40111k10] at q

private def lineT40111k10 : List Row := [⟨T4,⟨false,true,true,true⟩,gateT40111,exT40111k10⟩]

private theorem rowT40111k10 : Report 10 lineT40111k10 0 0 :=
  one (f:=gateT40111) (ex:=exT40111k10) completeT40111k10 countT40111k10 (by decide)

private theorem completeT41000k10 : Closed 10 T4 ⟨true,false,false,false⟩ := by
  intro u m h
  have q := sweepT41000k10 m h
  simp [exT41000k10] at q

private def lineT41000k10 : List Row := [⟨T4,⟨true,false,false,false⟩,gateT41000,exT41000k10⟩]

private theorem rowT41000k10 : Report 10 lineT41000k10 26 0 :=
  one (f:=gateT41000) (ex:=exT41000k10) completeT41000k10 countT41000k10 (by decide)

private theorem completeT41010k10 : Closed 10 T4 ⟨true,false,true,false⟩ := by
  intro u m h
  have q := sweepT41010k10 m h
  simp [exT41010k10] at q

private def lineT41010k10 : List Row := [⟨T4,⟨true,false,true,false⟩,gateT41010,exT41010k10⟩]

private theorem rowT41010k10 : Report 10 lineT41010k10 37 0 :=
  one (f:=gateT41010) (ex:=exT41010k10) completeT41010k10 countT41010k10 (by decide)

private theorem completeT41011k10 : Closed 10 T4 ⟨true,false,true,true⟩ := by
  intro u m h
  have q := sweepT41011k10 m h
  simp [exT41011k10] at q

private def lineT41011k10 : List Row := [⟨T4,⟨true,false,true,true⟩,gateT41011,exT41011k10⟩]

private theorem rowT41011k10 : Report 10 lineT41011k10 2 0 :=
  one (f:=gateT41011) (ex:=exT41011k10) completeT41011k10 countT41011k10 (by decide)

private theorem completeT41100k10 : Closed 10 T4 ⟨true,true,false,false⟩ := by
  intro u m h
  have q := sweepT41100k10 m h
  simp [exT41100k10] at q

private def lineT41100k10 : List Row := [⟨T4,⟨true,true,false,false⟩,gateT41100,exT41100k10⟩]

private theorem rowT41100k10 : Report 10 lineT41100k10 9 0 :=
  one (f:=gateT41100) (ex:=exT41100k10) completeT41100k10 countT41100k10 (by decide)

private theorem completeT41111k10 : Closed 10 T4 ⟨true,true,true,true⟩ := by
  intro u m h
  have q := sweepT41111k10 m h
  simp [exT41111k10] at q

private def lineT41111k10 : List Row := [⟨T4,⟨true,true,true,true⟩,gateT41111,exT41111k10⟩]

private theorem rowT41111k10 : Report 10 lineT41111k10 7 0 :=
  one (f:=gateT41111) (ex:=exT41111k10) completeT41111k10 countT41111k10 (by decide)

def groupT4k10 := (((lineT40000k10 ++ lineT40010k10) ++ (lineT40100k10 ++ (lineT40110k10 ++ lineT40111k10))) ++ ((lineT41000k10 ++ lineT41010k10) ++ (lineT41011k10 ++ (lineT41100k10 ++ lineT41111k10))))
theorem reportT4k10 : Report 10 groupT4k10 89 0 :=
  (join (join (join rowT40000k10 rowT40010k10) (join rowT40100k10 (join rowT40110k10 rowT40111k10))) (join (join rowT41000k10 rowT41010k10) (join rowT41011k10 (join rowT41100k10 rowT41111k10))))

private theorem completeT40000k11 : Closed 11 T4 ⟨false,false,false,false⟩ := by
  intro u m h
  have q := sweepT40000k11 m h
  simp [exT40000k11] at q

private def lineT40000k11 : List Row := [⟨T4,⟨false,false,false,false⟩,gateT40000,exT40000k11⟩]

private theorem rowT40000k11 : Report 11 lineT40000k11 5 0 :=
  one (f:=gateT40000) (ex:=exT40000k11) completeT40000k11 countT40000k11 (by decide)

private theorem completeT40010k11 : Closed 11 T4 ⟨false,false,true,false⟩ := by
  intro u m h
  have q := sweepT40010k11 m h
  simp [exT40010k11] at q

private def lineT40010k11 : List Row := [⟨T4,⟨false,false,true,false⟩,gateT40010,exT40010k11⟩]

private theorem rowT40010k11 : Report 11 lineT40010k11 2 0 :=
  one (f:=gateT40010) (ex:=exT40010k11) completeT40010k11 countT40010k11 (by decide)

private theorem completeT40100k11 : Closed 11 T4 ⟨false,true,false,false⟩ := by
  intro u m h
  have q := sweepT40100k11 m h
  simp [exT40100k11] at q

private def lineT40100k11 : List Row := [⟨T4,⟨false,true,false,false⟩,gateT40100,exT40100k11⟩]

private theorem rowT40100k11 : Report 11 lineT40100k11 5 0 :=
  one (f:=gateT40100) (ex:=exT40100k11) completeT40100k11 countT40100k11 (by decide)

private theorem completeT40110k11 : Closed 11 T4 ⟨false,true,true,false⟩ := by
  intro u m h
  have q := sweepT40110k11 m h
  simp [exT40110k11] at q

private def lineT40110k11 : List Row := [⟨T4,⟨false,true,true,false⟩,gateT40110,exT40110k11⟩]

private theorem rowT40110k11 : Report 11 lineT40110k11 4 0 :=
  one (f:=gateT40110) (ex:=exT40110k11) completeT40110k11 countT40110k11 (by decide)

private theorem completeT40111k11 : Closed 11 T4 ⟨false,true,true,true⟩ := by
  intro u m h
  have q := sweepT40111k11 m h
  simp [exT40111k11] at q

private def lineT40111k11 : List Row := [⟨T4,⟨false,true,true,true⟩,gateT40111,exT40111k11⟩]

private theorem rowT40111k11 : Report 11 lineT40111k11 0 0 :=
  one (f:=gateT40111) (ex:=exT40111k11) completeT40111k11 countT40111k11 (by decide)

private theorem completeT41000k11 : Closed 11 T4 ⟨true,false,false,false⟩ := by
  intro u m h
  have q := sweepT41000k11 m h
  simp [exT41000k11] at q

private def lineT41000k11 : List Row := [⟨T4,⟨true,false,false,false⟩,gateT41000,exT41000k11⟩]

private theorem rowT41000k11 : Report 11 lineT41000k11 46 0 :=
  one (f:=gateT41000) (ex:=exT41000k11) completeT41000k11 countT41000k11 (by decide)

private theorem completeT41010k11 : Closed 11 T4 ⟨true,false,true,false⟩ := by
  intro u m h
  have q := sweepT41010k11 m h
  simp [exT41010k11] at q

private def lineT41010k11 : List Row := [⟨T4,⟨true,false,true,false⟩,gateT41010,exT41010k11⟩]

private theorem rowT41010k11 : Report 11 lineT41010k11 69 0 :=
  one (f:=gateT41010) (ex:=exT41010k11) completeT41010k11 countT41010k11 (by decide)

private theorem completeT41011k11 : Closed 11 T4 ⟨true,false,true,true⟩ := by
  intro u m h
  have q := sweepT41011k11 m h
  simp [exT41011k11] at q

private def lineT41011k11 : List Row := [⟨T4,⟨true,false,true,true⟩,gateT41011,exT41011k11⟩]

private theorem rowT41011k11 : Report 11 lineT41011k11 5 0 :=
  one (f:=gateT41011) (ex:=exT41011k11) completeT41011k11 countT41011k11 (by decide)

private theorem completeT41100k11 : Closed 11 T4 ⟨true,true,false,false⟩ := by
  intro u m h
  have q := sweepT41100k11 m h
  simp [exT41100k11] at q

private def lineT41100k11 : List Row := [⟨T4,⟨true,true,false,false⟩,gateT41100,exT41100k11⟩]

private theorem rowT41100k11 : Report 11 lineT41100k11 17 0 :=
  one (f:=gateT41100) (ex:=exT41100k11) completeT41100k11 countT41100k11 (by decide)

private theorem completeT41111k11 : Closed 11 T4 ⟨true,true,true,true⟩ := by
  intro u m h
  have q := sweepT41111k11 m h
  simp [exT41111k11] at q

private def lineT41111k11 : List Row := [⟨T4,⟨true,true,true,true⟩,gateT41111,exT41111k11⟩]

private theorem rowT41111k11 : Report 11 lineT41111k11 12 0 :=
  one (f:=gateT41111) (ex:=exT41111k11) completeT41111k11 countT41111k11 (by decide)

def groupT4k11 := (((lineT40000k11 ++ lineT40010k11) ++ (lineT40100k11 ++ (lineT40110k11 ++ lineT40111k11))) ++ ((lineT41000k11 ++ lineT41010k11) ++ (lineT41011k11 ++ (lineT41100k11 ++ lineT41111k11))))
theorem reportT4k11 : Report 11 groupT4k11 165 0 :=
  (join (join (join rowT40000k11 rowT40010k11) (join rowT40100k11 (join rowT40110k11 rowT40111k11))) (join (join rowT41000k11 rowT41010k11) (join rowT41011k11 (join rowT41100k11 rowT41111k11))))

private theorem completeT40000k13 : Closed 13 T4 ⟨false,false,false,false⟩ := by
  intro u m h
  have q := sweepT40000k13 m h
  simp [exT40000k13] at q

private def lineT40000k13 : List Row := [⟨T4,⟨false,false,false,false⟩,gateT40000,exT40000k13⟩]

private theorem rowT40000k13 : Report 13 lineT40000k13 14 0 :=
  one (f:=gateT40000) (ex:=exT40000k13) completeT40000k13 countT40000k13 (by decide)

private theorem completeT40010k13 : Closed 13 T4 ⟨false,false,true,false⟩ := by
  intro u m h
  have q := sweepT40010k13 m h
  simp [exT40010k13] at q

private def lineT40010k13 : List Row := [⟨T4,⟨false,false,true,false⟩,gateT40010,exT40010k13⟩]

private theorem rowT40010k13 : Report 13 lineT40010k13 6 0 :=
  one (f:=gateT40010) (ex:=exT40010k13) completeT40010k13 countT40010k13 (by decide)

private theorem completeT40100k13 : Closed 13 T4 ⟨false,true,false,false⟩ := by
  intro u m h
  have q := sweepT40100k13 m h
  simp [exT40100k13] at q

private def lineT40100k13 : List Row := [⟨T4,⟨false,true,false,false⟩,gateT40100,exT40100k13⟩]

private theorem rowT40100k13 : Report 13 lineT40100k13 13 0 :=
  one (f:=gateT40100) (ex:=exT40100k13) completeT40100k13 countT40100k13 (by decide)

private theorem completeT40110k13 : Closed 13 T4 ⟨false,true,true,false⟩ := by
  intro u m h
  have q := sweepT40110k13 m h
  simp [exT40110k13] at q

private def lineT40110k13 : List Row := [⟨T4,⟨false,true,true,false⟩,gateT40110,exT40110k13⟩]

private theorem rowT40110k13 : Report 13 lineT40110k13 10 0 :=
  one (f:=gateT40110) (ex:=exT40110k13) completeT40110k13 countT40110k13 (by decide)

private theorem completeT40111k13 : Closed 13 T4 ⟨false,true,true,true⟩ := by
  intro u m h
  have q := sweepT40111k13 m h
  simp [exT40111k13] at q

private def lineT40111k13 : List Row := [⟨T4,⟨false,true,true,true⟩,gateT40111,exT40111k13⟩]

private theorem rowT40111k13 : Report 13 lineT40111k13 0 0 :=
  one (f:=gateT40111) (ex:=exT40111k13) completeT40111k13 countT40111k13 (by decide)

private theorem completeT41000k13 : Closed 13 T4 ⟨true,false,false,false⟩ := by
  intro u m h
  have q := sweepT41000k13 m h
  simp [exT41000k13] at q

private def lineT41000k13 : List Row := [⟨T4,⟨true,false,false,false⟩,gateT41000,exT41000k13⟩]

private theorem rowT41000k13 : Report 13 lineT41000k13 106 0 :=
  one (f:=gateT41000) (ex:=exT41000k13) completeT41000k13 countT41000k13 (by decide)

private theorem completeT41010k13 : Closed 13 T4 ⟨true,false,true,false⟩ := by
  intro u m h
  have q := sweepT41010k13 m h
  simp [exT41010k13] at q

private def lineT41010k13 : List Row := [⟨T4,⟨true,false,true,false⟩,gateT41010,exT41010k13⟩]

private theorem rowT41010k13 : Report 13 lineT41010k13 149 0 :=
  one (f:=gateT41010) (ex:=exT41010k13) completeT41010k13 countT41010k13 (by decide)

private theorem completeT41011k13 : Closed 13 T4 ⟨true,false,true,true⟩ := by
  intro u m h
  have q := sweepT41011k13 m h
  simp [exT41011k13] at q

private def lineT41011k13 : List Row := [⟨T4,⟨true,false,true,true⟩,gateT41011,exT41011k13⟩]

private theorem rowT41011k13 : Report 13 lineT41011k13 15 0 :=
  one (f:=gateT41011) (ex:=exT41011k13) completeT41011k13 countT41011k13 (by decide)

private theorem completeT41100k13 : Closed 13 T4 ⟨true,true,false,false⟩ := by
  intro u m h
  have q := sweepT41100k13 m h
  simp [exT41100k13] at q

private def lineT41100k13 : List Row := [⟨T4,⟨true,true,false,false⟩,gateT41100,exT41100k13⟩]

private theorem rowT41100k13 : Report 13 lineT41100k13 44 0 :=
  one (f:=gateT41100) (ex:=exT41100k13) completeT41100k13 countT41100k13 (by decide)

private theorem completeT41110k13 : Closed 13 T4 ⟨true,true,true,false⟩ := by
  intro u m h
  have q := sweepT41110k13 m h
  simp [exT41110k13] at q

private def lineT41110k13 : List Row := [⟨T4,⟨true,true,true,false⟩,gateT41110,exT41110k13⟩]

private theorem rowT41110k13 : Report 13 lineT41110k13 35 0 :=
  one (f:=gateT41110) (ex:=exT41110k13) completeT41110k13 countT41110k13 (by decide)

private theorem completeT41111k13 : Closed 13 T4 ⟨true,true,true,true⟩ := by
  intro u m h
  have q := sweepT41111k13 m h
  simp [exT41111k13] at q

private def lineT41111k13 : List Row := [⟨T4,⟨true,true,true,true⟩,gateT41111,exT41111k13⟩]

private theorem rowT41111k13 : Report 13 lineT41111k13 32 0 :=
  one (f:=gateT41111) (ex:=exT41111k13) completeT41111k13 countT41111k13 (by decide)

def groupT4k13 := (((lineT40000k13 ++ lineT40010k13) ++ (lineT40100k13 ++ (lineT40110k13 ++ lineT40111k13))) ++ ((lineT41000k13 ++ (lineT41010k13 ++ lineT41011k13)) ++ (lineT41100k13 ++ (lineT41110k13 ++ lineT41111k13))))
theorem reportT4k13 : Report 13 groupT4k13 424 0 :=
  (join (join (join rowT40000k13 rowT40010k13) (join rowT40100k13 (join rowT40110k13 rowT40111k13))) (join (join rowT41000k13 (join rowT41010k13 rowT41011k13)) (join rowT41100k13 (join rowT41110k13 rowT41111k13))))

private theorem completeT40000k17 : Closed 17 T4 ⟨false,false,false,false⟩ := by
  intro u m h
  have q := sweepT40000k17 m h
  simp [exT40000k17] at q

private def lineT40000k17 : List Row := [⟨T4,⟨false,false,false,false⟩,gateT40000,exT40000k17⟩]

private theorem rowT40000k17 : Report 17 lineT40000k17 62 0 :=
  one (f:=gateT40000) (ex:=exT40000k17) completeT40000k17 countT40000k17 (by decide)

private theorem completeT40010k17 : Closed 17 T4 ⟨false,false,true,false⟩ := by
  intro u m h
  have q := sweepT40010k17 m h
  simp [exT40010k17] at q

private def lineT40010k17 : List Row := [⟨T4,⟨false,false,true,false⟩,gateT40010,exT40010k17⟩]

private theorem rowT40010k17 : Report 17 lineT40010k17 32 0 :=
  one (f:=gateT40010) (ex:=exT40010k17) completeT40010k17 countT40010k17 (by decide)

private theorem completeT40100k17 : Closed 17 T4 ⟨false,true,false,false⟩ := by
  intro u m h
  have q := sweepT40100k17 m h
  simp [exT40100k17] at q

private def lineT40100k17 : List Row := [⟨T4,⟨false,true,false,false⟩,gateT40100,exT40100k17⟩]

private theorem rowT40100k17 : Report 17 lineT40100k17 58 0 :=
  one (f:=gateT40100) (ex:=exT40100k17) completeT40100k17 countT40100k17 (by decide)

private theorem completeT40110k17 : Closed 17 T4 ⟨false,true,true,false⟩ := by
  intro u m h
  have q := sweepT40110k17 m h
  simp [exT40110k17] at q

private def lineT40110k17 : List Row := [⟨T4,⟨false,true,true,false⟩,gateT40110,exT40110k17⟩]

private theorem rowT40110k17 : Report 17 lineT40110k17 44 0 :=
  one (f:=gateT40110) (ex:=exT40110k17) completeT40110k17 countT40110k17 (by decide)

private theorem completeT40111k17 : Closed 17 T4 ⟨false,true,true,true⟩ := by
  intro u m h
  have q := sweepT40111k17 m h
  simp [exT40111k17] at q

private def lineT40111k17 : List Row := [⟨T4,⟨false,true,true,true⟩,gateT40111,exT40111k17⟩]

private theorem rowT40111k17 : Report 17 lineT40111k17 2 0 :=
  one (f:=gateT40111) (ex:=exT40111k17) completeT40111k17 countT40111k17 (by decide)

private theorem completeT41000k17 : Closed 17 T4 ⟨true,false,false,false⟩ := by
  intro u m h
  have q := sweepT41000k17 m h
  simp [exT41000k17] at q

private def lineT41000k17 : List Row := [⟨T4,⟨true,false,false,false⟩,gateT41000,exT41000k17⟩]

private theorem rowT41000k17 : Report 17 lineT41000k17 337 0 :=
  one (f:=gateT41000) (ex:=exT41000k17) completeT41000k17 countT41000k17 (by decide)

private theorem completeT41010k17 : Closed 17 T4 ⟨true,false,true,false⟩ := by
  intro u m h
  have q := sweepT41010k17 m h
  simp [exT41010k17] at q

private def lineT41010k17 : List Row := [⟨T4,⟨true,false,true,false⟩,gateT41010,exT41010k17⟩]

private theorem rowT41010k17 : Report 17 lineT41010k17 504 0 :=
  one (f:=gateT41010) (ex:=exT41010k17) completeT41010k17 countT41010k17 (by decide)

private theorem completeT41011k17 : Closed 17 T4 ⟨true,false,true,true⟩ := by
  intro u m h
  have q := sweepT41011k17 m h
  simp [exT41011k17] at q

private def lineT41011k17 : List Row := [⟨T4,⟨true,false,true,true⟩,gateT41011,exT41011k17⟩]

private theorem rowT41011k17 : Report 17 lineT41011k17 62 0 :=
  one (f:=gateT41011) (ex:=exT41011k17) completeT41011k17 countT41011k17 (by decide)

private theorem completeT41100k17 : Closed 17 T4 ⟨true,true,false,false⟩ := by
  intro u m h
  have q := sweepT41100k17 m h
  simp [exT41100k17] at q

private def lineT41100k17 : List Row := [⟨T4,⟨true,true,false,false⟩,gateT41100,exT41100k17⟩]

private theorem rowT41100k17 : Report 17 lineT41100k17 143 0 :=
  one (f:=gateT41100) (ex:=exT41100k17) completeT41100k17 countT41100k17 (by decide)

private theorem completeT41111k17 : Closed 17 T4 ⟨true,true,true,true⟩ := by
  intro u m h
  have q := sweepT41111k17 m h
  simp [exT41111k17] at q

private def lineT41111k17 : List Row := [⟨T4,⟨true,true,true,true⟩,gateT41111,exT41111k17⟩]

private theorem rowT41111k17 : Report 17 lineT41111k17 106 0 :=
  one (f:=gateT41111) (ex:=exT41111k17) completeT41111k17 countT41111k17 (by decide)

def groupT4k17 := (((lineT40000k17 ++ lineT40010k17) ++ (lineT40100k17 ++ (lineT40110k17 ++ lineT40111k17))) ++ ((lineT41000k17 ++ lineT41010k17) ++ (lineT41011k17 ++ (lineT41100k17 ++ lineT41111k17))))
theorem reportT4k17 : Report 17 groupT4k17 1350 0 :=
  (join (join (join rowT40000k17 rowT40010k17) (join rowT40100k17 (join rowT40110k17 rowT40111k17))) (join (join rowT41000k17 rowT41010k17) (join rowT41011k17 (join rowT41100k17 rowT41111k17))))

#print axioms reportT4k17
end Gate66
