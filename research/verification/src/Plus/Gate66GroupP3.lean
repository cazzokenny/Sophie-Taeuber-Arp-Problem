import Plus.Gate66Ledger
import Plus.Gate66RunP30000
import Plus.Gate66RunP30001
import Plus.Gate66RunP30010
import Plus.Gate66RareP30011
import Plus.Gate66RunP31000
import Plus.Gate66RunP31001
import Plus.Gate66RunP31010
import Plus.Gate66RunP31011
import Plus.Gate66RunP31100
import Plus.Gate66RunP31101
import Plus.Gate66RunP31110
import Plus.Gate66RunP31111
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private theorem completeP30000k10 : Closed 10 P3 ⟨false,false,false,false⟩ := by
  intro u m h
  have q := sweepP30000k10 m h
  simp [exP30000k10] at q

private def lineP30000k10 : List Row := [⟨P3,⟨false,false,false,false⟩,gateP30000,exP30000k10⟩]

private theorem rowP30000k10 : Report 10 lineP30000k10 8 0 :=
  one (f:=gateP30000) (ex:=exP30000k10) completeP30000k10 countP30000k10 (by decide)

private theorem completeP30001k10 : Closed 10 P3 ⟨false,false,false,true⟩ := by
  intro u m h
  have q := sweepP30001k10 m h
  simp [exP30001k10] at q

private def lineP30001k10 : List Row := [⟨P3,⟨false,false,false,true⟩,gateP30001,exP30001k10⟩]

private theorem rowP30001k10 : Report 10 lineP30001k10 1 0 :=
  one (f:=gateP30001) (ex:=exP30001k10) completeP30001k10 countP30001k10 (by decide)

private theorem completeP30010k10 : Closed 10 P3 ⟨false,false,true,false⟩ := by
  intro u m h
  have q := sweepP30010k10 m h
  simp [exP30010k10] at q

private def lineP30010k10 : List Row := [⟨P3,⟨false,false,true,false⟩,gateP30010,exP30010k10⟩]

private theorem rowP30010k10 : Report 10 lineP30010k10 2 0 :=
  one (f:=gateP30010) (ex:=exP30010k10) completeP30010k10 countP30010k10 (by decide)

private theorem completeP30011k10 : Closed 10 P3 ⟨false,false,true,true⟩ := by
  intro u m h
  have q := sweepP30011k10 m h
  exact lastP30011k10 q h

private def lineP30011k10 : List Row := [⟨P3,⟨false,false,true,true⟩,gateP30011,exP30011k10⟩]

private theorem rowP30011k10 : Report 10 lineP30011k10 1 1 :=
  one (f:=gateP30011) (ex:=exP30011k10) completeP30011k10 countP30011k10 (by decide)

private theorem completeP31000k10 : Closed 10 P3 ⟨true,false,false,false⟩ := by
  intro u m h
  have q := sweepP31000k10 m h
  simp [exP31000k10] at q

private def lineP31000k10 : List Row := [⟨P3,⟨true,false,false,false⟩,gateP31000,exP31000k10⟩]

private theorem rowP31000k10 : Report 10 lineP31000k10 16 0 :=
  one (f:=gateP31000) (ex:=exP31000k10) completeP31000k10 countP31000k10 (by decide)

private theorem completeP31001k10 : Closed 10 P3 ⟨true,false,false,true⟩ := by
  intro u m h
  have q := sweepP31001k10 m h
  simp [exP31001k10] at q

private def lineP31001k10 : List Row := [⟨P3,⟨true,false,false,true⟩,gateP31001,exP31001k10⟩]

private theorem rowP31001k10 : Report 10 lineP31001k10 32 0 :=
  one (f:=gateP31001) (ex:=exP31001k10) completeP31001k10 countP31001k10 (by decide)

private theorem completeP31010k10 : Closed 10 P3 ⟨true,false,true,false⟩ := by
  intro u m h
  have q := sweepP31010k10 m h
  simp [exP31010k10] at q

private def lineP31010k10 : List Row := [⟨P3,⟨true,false,true,false⟩,gateP31010,exP31010k10⟩]

private theorem rowP31010k10 : Report 10 lineP31010k10 11 0 :=
  one (f:=gateP31010) (ex:=exP31010k10) completeP31010k10 countP31010k10 (by decide)

private theorem completeP31011k10 : Closed 10 P3 ⟨true,false,true,true⟩ := by
  intro u m h
  have q := sweepP31011k10 m h
  simp [exP31011k10] at q

private def lineP31011k10 : List Row := [⟨P3,⟨true,false,true,true⟩,gateP31011,exP31011k10⟩]

private theorem rowP31011k10 : Report 10 lineP31011k10 16 0 :=
  one (f:=gateP31011) (ex:=exP31011k10) completeP31011k10 countP31011k10 (by decide)

private theorem completeP31100k10 : Closed 10 P3 ⟨true,true,false,false⟩ := by
  intro u m h
  have q := sweepP31100k10 m h
  simp [exP31100k10] at q

private def lineP31100k10 : List Row := [⟨P3,⟨true,true,false,false⟩,gateP31100,exP31100k10⟩]

private theorem rowP31100k10 : Report 10 lineP31100k10 1 0 :=
  one (f:=gateP31100) (ex:=exP31100k10) completeP31100k10 countP31100k10 (by decide)

private theorem completeP31101k10 : Closed 10 P3 ⟨true,true,false,true⟩ := by
  intro u m h
  have q := sweepP31101k10 m h
  simp [exP31101k10] at q

private def lineP31101k10 : List Row := [⟨P3,⟨true,true,false,true⟩,gateP31101,exP31101k10⟩]

private theorem rowP31101k10 : Report 10 lineP31101k10 1 0 :=
  one (f:=gateP31101) (ex:=exP31101k10) completeP31101k10 countP31101k10 (by decide)

private theorem completeP31110k10 : Closed 10 P3 ⟨true,true,true,false⟩ := by
  intro u m h
  have q := sweepP31110k10 m h
  simp [exP31110k10] at q

private def lineP31110k10 : List Row := [⟨P3,⟨true,true,true,false⟩,gateP31110,exP31110k10⟩]

private theorem rowP31110k10 : Report 10 lineP31110k10 2 0 :=
  one (f:=gateP31110) (ex:=exP31110k10) completeP31110k10 countP31110k10 (by decide)

private theorem completeP31111k10 : Closed 10 P3 ⟨true,true,true,true⟩ := by
  intro u m h
  have q := sweepP31111k10 m h
  simp [exP31111k10] at q

private def lineP31111k10 : List Row := [⟨P3,⟨true,true,true,true⟩,gateP31111,exP31111k10⟩]

private theorem rowP31111k10 : Report 10 lineP31111k10 8 0 :=
  one (f:=gateP31111) (ex:=exP31111k10) completeP31111k10 countP31111k10 (by decide)

def groupP3k10 := (((lineP30000k10 ++ (lineP30001k10 ++ lineP30010k10)) ++ (lineP30011k10 ++ (lineP31000k10 ++ lineP31001k10))) ++ ((lineP31010k10 ++ (lineP31011k10 ++ lineP31100k10)) ++ (lineP31101k10 ++ (lineP31110k10 ++ lineP31111k10))))
theorem reportP3k10 : Report 10 groupP3k10 99 1 :=
  (join (join (join rowP30000k10 (join rowP30001k10 rowP30010k10)) (join rowP30011k10 (join rowP31000k10 rowP31001k10))) (join (join rowP31010k10 (join rowP31011k10 rowP31100k10)) (join rowP31101k10 (join rowP31110k10 rowP31111k10))))

private theorem completeP30000k11 : Closed 11 P3 ⟨false,false,false,false⟩ := by
  intro u m h
  have q := sweepP30000k11 m h
  simp [exP30000k11] at q

private def lineP30000k11 : List Row := [⟨P3,⟨false,false,false,false⟩,gateP30000,exP30000k11⟩]

private theorem rowP30000k11 : Report 11 lineP30000k11 14 0 :=
  one (f:=gateP30000) (ex:=exP30000k11) completeP30000k11 countP30000k11 (by decide)

private theorem completeP30001k11 : Closed 11 P3 ⟨false,false,false,true⟩ := by
  intro u m h
  have q := sweepP30001k11 m h
  simp [exP30001k11] at q

private def lineP30001k11 : List Row := [⟨P3,⟨false,false,false,true⟩,gateP30001,exP30001k11⟩]

private theorem rowP30001k11 : Report 11 lineP30001k11 3 0 :=
  one (f:=gateP30001) (ex:=exP30001k11) completeP30001k11 countP30001k11 (by decide)

private theorem completeP30010k11 : Closed 11 P3 ⟨false,false,true,false⟩ := by
  intro u m h
  have q := sweepP30010k11 m h
  simp [exP30010k11] at q

private def lineP30010k11 : List Row := [⟨P3,⟨false,false,true,false⟩,gateP30010,exP30010k11⟩]

private theorem rowP30010k11 : Report 11 lineP30010k11 6 0 :=
  one (f:=gateP30010) (ex:=exP30010k11) completeP30010k11 countP30010k11 (by decide)

private theorem completeP30011k11 : Closed 11 P3 ⟨false,false,true,true⟩ := by
  intro u m h
  have q := sweepP30011k11 m h
  simp [exP30011k11] at q

private def lineP30011k11 : List Row := [⟨P3,⟨false,false,true,true⟩,gateP30011,exP30011k11⟩]

private theorem rowP30011k11 : Report 11 lineP30011k11 1 0 :=
  one (f:=gateP30011) (ex:=exP30011k11) completeP30011k11 countP30011k11 (by decide)

private theorem completeP31000k11 : Closed 11 P3 ⟨true,false,false,false⟩ := by
  intro u m h
  have q := sweepP31000k11 m h
  simp [exP31000k11] at q

private def lineP31000k11 : List Row := [⟨P3,⟨true,false,false,false⟩,gateP31000,exP31000k11⟩]

private theorem rowP31000k11 : Report 11 lineP31000k11 26 0 :=
  one (f:=gateP31000) (ex:=exP31000k11) completeP31000k11 countP31000k11 (by decide)

private theorem completeP31001k11 : Closed 11 P3 ⟨true,false,false,true⟩ := by
  intro u m h
  have q := sweepP31001k11 m h
  simp [exP31001k11] at q

private def lineP31001k11 : List Row := [⟨P3,⟨true,false,false,true⟩,gateP31001,exP31001k11⟩]

private theorem rowP31001k11 : Report 11 lineP31001k11 53 0 :=
  one (f:=gateP31001) (ex:=exP31001k11) completeP31001k11 countP31001k11 (by decide)

private theorem completeP31010k11 : Closed 11 P3 ⟨true,false,true,false⟩ := by
  intro u m h
  have q := sweepP31010k11 m h
  simp [exP31010k11] at q

private def lineP31010k11 : List Row := [⟨P3,⟨true,false,true,false⟩,gateP31010,exP31010k11⟩]

private theorem rowP31010k11 : Report 11 lineP31010k11 17 0 :=
  one (f:=gateP31010) (ex:=exP31010k11) completeP31010k11 countP31010k11 (by decide)

private theorem completeP31011k11 : Closed 11 P3 ⟨true,false,true,true⟩ := by
  intro u m h
  have q := sweepP31011k11 m h
  simp [exP31011k11] at q

private def lineP31011k11 : List Row := [⟨P3,⟨true,false,true,true⟩,gateP31011,exP31011k11⟩]

private theorem rowP31011k11 : Report 11 lineP31011k11 25 0 :=
  one (f:=gateP31011) (ex:=exP31011k11) completeP31011k11 countP31011k11 (by decide)

private theorem completeP31100k11 : Closed 11 P3 ⟨true,true,false,false⟩ := by
  intro u m h
  have q := sweepP31100k11 m h
  simp [exP31100k11] at q

private def lineP31100k11 : List Row := [⟨P3,⟨true,true,false,false⟩,gateP31100,exP31100k11⟩]

private theorem rowP31100k11 : Report 11 lineP31100k11 2 0 :=
  one (f:=gateP31100) (ex:=exP31100k11) completeP31100k11 countP31100k11 (by decide)

private theorem completeP31101k11 : Closed 11 P3 ⟨true,true,false,true⟩ := by
  intro u m h
  have q := sweepP31101k11 m h
  simp [exP31101k11] at q

private def lineP31101k11 : List Row := [⟨P3,⟨true,true,false,true⟩,gateP31101,exP31101k11⟩]

private theorem rowP31101k11 : Report 11 lineP31101k11 3 0 :=
  one (f:=gateP31101) (ex:=exP31101k11) completeP31101k11 countP31101k11 (by decide)

private theorem completeP31110k11 : Closed 11 P3 ⟨true,true,true,false⟩ := by
  intro u m h
  have q := sweepP31110k11 m h
  simp [exP31110k11] at q

private def lineP31110k11 : List Row := [⟨P3,⟨true,true,true,false⟩,gateP31110,exP31110k11⟩]

private theorem rowP31110k11 : Report 11 lineP31110k11 6 0 :=
  one (f:=gateP31110) (ex:=exP31110k11) completeP31110k11 countP31110k11 (by decide)

private theorem completeP31111k11 : Closed 11 P3 ⟨true,true,true,true⟩ := by
  intro u m h
  have q := sweepP31111k11 m h
  simp [exP31111k11] at q

private def lineP31111k11 : List Row := [⟨P3,⟨true,true,true,true⟩,gateP31111,exP31111k11⟩]

private theorem rowP31111k11 : Report 11 lineP31111k11 13 0 :=
  one (f:=gateP31111) (ex:=exP31111k11) completeP31111k11 countP31111k11 (by decide)

def groupP3k11 := (((lineP30000k11 ++ (lineP30001k11 ++ lineP30010k11)) ++ (lineP30011k11 ++ (lineP31000k11 ++ lineP31001k11))) ++ ((lineP31010k11 ++ (lineP31011k11 ++ lineP31100k11)) ++ (lineP31101k11 ++ (lineP31110k11 ++ lineP31111k11))))
theorem reportP3k11 : Report 11 groupP3k11 169 0 :=
  (join (join (join rowP30000k11 (join rowP30001k11 rowP30010k11)) (join rowP30011k11 (join rowP31000k11 rowP31001k11))) (join (join rowP31010k11 (join rowP31011k11 rowP31100k11)) (join rowP31101k11 (join rowP31110k11 rowP31111k11))))

private theorem completeP30000k13 : Closed 13 P3 ⟨false,false,false,false⟩ := by
  intro u m h
  have q := sweepP30000k13 m h
  simp [exP30000k13] at q

private def lineP30000k13 : List Row := [⟨P3,⟨false,false,false,false⟩,gateP30000,exP30000k13⟩]

private theorem rowP30000k13 : Report 13 lineP30000k13 33 0 :=
  one (f:=gateP30000) (ex:=exP30000k13) completeP30000k13 countP30000k13 (by decide)

private theorem completeP30001k13 : Closed 13 P3 ⟨false,false,false,true⟩ := by
  intro u m h
  have q := sweepP30001k13 m h
  simp [exP30001k13] at q

private def lineP30001k13 : List Row := [⟨P3,⟨false,false,false,true⟩,gateP30001,exP30001k13⟩]

private theorem rowP30001k13 : Report 13 lineP30001k13 8 0 :=
  one (f:=gateP30001) (ex:=exP30001k13) completeP30001k13 countP30001k13 (by decide)

private theorem completeP30010k13 : Closed 13 P3 ⟨false,false,true,false⟩ := by
  intro u m h
  have q := sweepP30010k13 m h
  simp [exP30010k13] at q

private def lineP30010k13 : List Row := [⟨P3,⟨false,false,true,false⟩,gateP30010,exP30010k13⟩]

private theorem rowP30010k13 : Report 13 lineP30010k13 16 0 :=
  one (f:=gateP30010) (ex:=exP30010k13) completeP30010k13 countP30010k13 (by decide)

private theorem completeP30011k13 : Closed 13 P3 ⟨false,false,true,true⟩ := by
  intro u m h
  have q := sweepP30011k13 m h
  exact lastP30011k13 q h

private def lineP30011k13 : List Row := [⟨P3,⟨false,false,true,true⟩,gateP30011,exP30011k13⟩]

private theorem rowP30011k13 : Report 13 lineP30011k13 5 1 :=
  one (f:=gateP30011) (ex:=exP30011k13) completeP30011k13 countP30011k13 (by decide)

private theorem completeP31000k13 : Closed 13 P3 ⟨true,false,false,false⟩ := by
  intro u m h
  have q := sweepP31000k13 m h
  simp [exP31000k13] at q

private def lineP31000k13 : List Row := [⟨P3,⟨true,false,false,false⟩,gateP31000,exP31000k13⟩]

private theorem rowP31000k13 : Report 13 lineP31000k13 61 0 :=
  one (f:=gateP31000) (ex:=exP31000k13) completeP31000k13 countP31000k13 (by decide)

private theorem completeP31001k13 : Closed 13 P3 ⟨true,false,false,true⟩ := by
  intro u m h
  have q := sweepP31001k13 m h
  simp [exP31001k13] at q

private def lineP31001k13 : List Row := [⟨P3,⟨true,false,false,true⟩,gateP31001,exP31001k13⟩]

private theorem rowP31001k13 : Report 13 lineP31001k13 117 0 :=
  one (f:=gateP31001) (ex:=exP31001k13) completeP31001k13 countP31001k13 (by decide)

private theorem completeP31010k13 : Closed 13 P3 ⟨true,false,true,false⟩ := by
  intro u m h
  have q := sweepP31010k13 m h
  simp [exP31010k13] at q

private def lineP31010k13 : List Row := [⟨P3,⟨true,false,true,false⟩,gateP31010,exP31010k13⟩]

private theorem rowP31010k13 : Report 13 lineP31010k13 42 0 :=
  one (f:=gateP31010) (ex:=exP31010k13) completeP31010k13 countP31010k13 (by decide)

private theorem completeP31011k13 : Closed 13 P3 ⟨true,false,true,true⟩ := by
  intro u m h
  have q := sweepP31011k13 m h
  simp [exP31011k13] at q

private def lineP31011k13 : List Row := [⟨P3,⟨true,false,true,true⟩,gateP31011,exP31011k13⟩]

private theorem rowP31011k13 : Report 13 lineP31011k13 59 0 :=
  one (f:=gateP31011) (ex:=exP31011k13) completeP31011k13 countP31011k13 (by decide)

private theorem completeP31100k13 : Closed 13 P3 ⟨true,true,false,false⟩ := by
  intro u m h
  have q := sweepP31100k13 m h
  simp [exP31100k13] at q

private def lineP31100k13 : List Row := [⟨P3,⟨true,true,false,false⟩,gateP31100,exP31100k13⟩]

private theorem rowP31100k13 : Report 13 lineP31100k13 6 0 :=
  one (f:=gateP31100) (ex:=exP31100k13) completeP31100k13 countP31100k13 (by decide)

private theorem completeP31101k13 : Closed 13 P3 ⟨true,true,false,true⟩ := by
  intro u m h
  have q := sweepP31101k13 m h
  simp [exP31101k13] at q

private def lineP31101k13 : List Row := [⟨P3,⟨true,true,false,true⟩,gateP31101,exP31101k13⟩]

private theorem rowP31101k13 : Report 13 lineP31101k13 8 0 :=
  one (f:=gateP31101) (ex:=exP31101k13) completeP31101k13 countP31101k13 (by decide)

private theorem completeP31110k13 : Closed 13 P3 ⟨true,true,true,false⟩ := by
  intro u m h
  have q := sweepP31110k13 m h
  simp [exP31110k13] at q

private def lineP31110k13 : List Row := [⟨P3,⟨true,true,true,false⟩,gateP31110,exP31110k13⟩]

private theorem rowP31110k13 : Report 13 lineP31110k13 16 0 :=
  one (f:=gateP31110) (ex:=exP31110k13) completeP31110k13 countP31110k13 (by decide)

private theorem completeP31111k13 : Closed 13 P3 ⟨true,true,true,true⟩ := by
  intro u m h
  have q := sweepP31111k13 m h
  simp [exP31111k13] at q

private def lineP31111k13 : List Row := [⟨P3,⟨true,true,true,true⟩,gateP31111,exP31111k13⟩]

private theorem rowP31111k13 : Report 13 lineP31111k13 32 0 :=
  one (f:=gateP31111) (ex:=exP31111k13) completeP31111k13 countP31111k13 (by decide)

def groupP3k13 := (((lineP30000k13 ++ (lineP30001k13 ++ lineP30010k13)) ++ (lineP30011k13 ++ (lineP31000k13 ++ lineP31001k13))) ++ ((lineP31010k13 ++ (lineP31011k13 ++ lineP31100k13)) ++ (lineP31101k13 ++ (lineP31110k13 ++ lineP31111k13))))
theorem reportP3k13 : Report 13 groupP3k13 403 1 :=
  (join (join (join rowP30000k13 (join rowP30001k13 rowP30010k13)) (join rowP30011k13 (join rowP31000k13 rowP31001k13))) (join (join rowP31010k13 (join rowP31011k13 rowP31100k13)) (join rowP31101k13 (join rowP31110k13 rowP31111k13))))

private theorem completeP30000k17 : Closed 17 P3 ⟨false,false,false,false⟩ := by
  intro u m h
  have q := sweepP30000k17 m h
  simp [exP30000k17] at q

private def lineP30000k17 : List Row := [⟨P3,⟨false,false,false,false⟩,gateP30000,exP30000k17⟩]

private theorem rowP30000k17 : Report 17 lineP30000k17 125 0 :=
  one (f:=gateP30000) (ex:=exP30000k17) completeP30000k17 countP30000k17 (by decide)

private theorem completeP30001k17 : Closed 17 P3 ⟨false,false,false,true⟩ := by
  intro u m h
  have q := sweepP30001k17 m h
  simp [exP30001k17] at q

private def lineP30001k17 : List Row := [⟨P3,⟨false,false,false,true⟩,gateP30001,exP30001k17⟩]

private theorem rowP30001k17 : Report 17 lineP30001k17 35 0 :=
  one (f:=gateP30001) (ex:=exP30001k17) completeP30001k17 countP30001k17 (by decide)

private theorem completeP30010k17 : Closed 17 P3 ⟨false,false,true,false⟩ := by
  intro u m h
  have q := sweepP30010k17 m h
  simp [exP30010k17] at q

private def lineP30010k17 : List Row := [⟨P3,⟨false,false,true,false⟩,gateP30010,exP30010k17⟩]

private theorem rowP30010k17 : Report 17 lineP30010k17 71 0 :=
  one (f:=gateP30010) (ex:=exP30010k17) completeP30010k17 countP30010k17 (by decide)

private theorem completeP30011k17 : Closed 17 P3 ⟨false,false,true,true⟩ := by
  intro u m h
  have q := sweepP30011k17 m h
  exact lastP30011k17 q h

private def lineP30011k17 : List Row := [⟨P3,⟨false,false,true,true⟩,gateP30011,exP30011k17⟩]

private theorem rowP30011k17 : Report 17 lineP30011k17 28 3 :=
  one (f:=gateP30011) (ex:=exP30011k17) completeP30011k17 countP30011k17 (by decide)

private theorem completeP31000k17 : Closed 17 P3 ⟨true,false,false,false⟩ := by
  intro u m h
  have q := sweepP31000k17 m h
  simp [exP31000k17] at q

private def lineP31000k17 : List Row := [⟨P3,⟨true,false,false,false⟩,gateP31000,exP31000k17⟩]

private theorem rowP31000k17 : Report 17 lineP31000k17 224 0 :=
  one (f:=gateP31000) (ex:=exP31000k17) completeP31000k17 countP31000k17 (by decide)

private theorem completeP31001k17 : Closed 17 P3 ⟨true,false,false,true⟩ := by
  intro u m h
  have q := sweepP31001k17 m h
  simp [exP31001k17] at q

private def lineP31001k17 : List Row := [⟨P3,⟨true,false,false,true⟩,gateP31001,exP31001k17⟩]

private theorem rowP31001k17 : Report 17 lineP31001k17 408 0 :=
  one (f:=gateP31001) (ex:=exP31001k17) completeP31001k17 countP31001k17 (by decide)

private theorem completeP31010k17 : Closed 17 P3 ⟨true,false,true,false⟩ := by
  intro u m h
  have q := sweepP31010k17 m h
  simp [exP31010k17] at q

private def lineP31010k17 : List Row := [⟨P3,⟨true,false,true,false⟩,gateP31010,exP31010k17⟩]

private theorem rowP31010k17 : Report 17 lineP31010k17 156 0 :=
  one (f:=gateP31010) (ex:=exP31010k17) completeP31010k17 countP31010k17 (by decide)

private theorem completeP31011k17 : Closed 17 P3 ⟨true,false,true,true⟩ := by
  intro u m h
  have q := sweepP31011k17 m h
  simp [exP31011k17] at q

private def lineP31011k17 : List Row := [⟨P3,⟨true,false,true,true⟩,gateP31011,exP31011k17⟩]

private theorem rowP31011k17 : Report 17 lineP31011k17 218 0 :=
  one (f:=gateP31011) (ex:=exP31011k17) completeP31011k17 countP31011k17 (by decide)

private theorem completeP31100k17 : Closed 17 P3 ⟨true,true,false,false⟩ := by
  intro u m h
  have q := sweepP31100k17 m h
  simp [exP31100k17] at q

private def lineP31100k17 : List Row := [⟨P3,⟨true,true,false,false⟩,gateP31100,exP31100k17⟩]

private theorem rowP31100k17 : Report 17 lineP31100k17 33 0 :=
  one (f:=gateP31100) (ex:=exP31100k17) completeP31100k17 countP31100k17 (by decide)

private theorem completeP31101k17 : Closed 17 P3 ⟨true,true,false,true⟩ := by
  intro u m h
  have q := sweepP31101k17 m h
  simp [exP31101k17] at q

private def lineP31101k17 : List Row := [⟨P3,⟨true,true,false,true⟩,gateP31101,exP31101k17⟩]

private theorem rowP31101k17 : Report 17 lineP31101k17 35 0 :=
  one (f:=gateP31101) (ex:=exP31101k17) completeP31101k17 countP31101k17 (by decide)

private theorem completeP31110k17 : Closed 17 P3 ⟨true,true,true,false⟩ := by
  intro u m h
  have q := sweepP31110k17 m h
  simp [exP31110k17] at q

private def lineP31110k17 : List Row := [⟨P3,⟨true,true,true,false⟩,gateP31110,exP31110k17⟩]

private theorem rowP31110k17 : Report 17 lineP31110k17 71 0 :=
  one (f:=gateP31110) (ex:=exP31110k17) completeP31110k17 countP31110k17 (by decide)

private theorem completeP31111k17 : Closed 17 P3 ⟨true,true,true,true⟩ := by
  intro u m h
  have q := sweepP31111k17 m h
  simp [exP31111k17] at q

private def lineP31111k17 : List Row := [⟨P3,⟨true,true,true,true⟩,gateP31111,exP31111k17⟩]

private theorem rowP31111k17 : Report 17 lineP31111k17 120 0 :=
  one (f:=gateP31111) (ex:=exP31111k17) completeP31111k17 countP31111k17 (by decide)

def groupP3k17 := (((lineP30000k17 ++ (lineP30001k17 ++ lineP30010k17)) ++ (lineP30011k17 ++ (lineP31000k17 ++ lineP31001k17))) ++ ((lineP31010k17 ++ (lineP31011k17 ++ lineP31100k17)) ++ (lineP31101k17 ++ (lineP31110k17 ++ lineP31111k17))))
theorem reportP3k17 : Report 17 groupP3k17 1524 3 :=
  (join (join (join rowP30000k17 (join rowP30001k17 rowP30010k17)) (join rowP30011k17 (join rowP31000k17 rowP31001k17))) (join (join rowP31010k17 (join rowP31011k17 rowP31100k17)) (join rowP31101k17 (join rowP31110k17 rowP31111k17))))

#print axioms reportP3k17
end Gate66
