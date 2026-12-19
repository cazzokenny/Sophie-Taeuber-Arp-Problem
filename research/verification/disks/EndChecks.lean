import Reconstruction
open Poly HalfNet Search74 System75 Rebuild77
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

namespace Readback

abbrev Label := Nat × Nat

def ring {α : Type} (l : List α) := l.zip (l.drop 1 ++ l.take 1)

def entries (l : List Label) : Row :=
  (ring (ring l)).map fun ⟨(u,a),(_,b)⟩ =>
    ⟨a.1,b.1,((a.2:Int)-u.2)%6,a.2⟩

def point (rs : List Box) (u : Row) : V :=
  let component (i : Nat) := u.findSome? fun e =>
    let n := e.d.toNat
    let h := ContactOrder.level (ContactOrder.atBox rs e.a) (ContactOrder.toNormal n)
    if n%3=i then some (if n<3 then h else -h) else none
  -- The first three components are y, -x, -(x+y).
  let a := component 0
  let b := component 1
  let c := (component 2).getD 0
  ⟨-(b.getD (c+a.getD 0)),a.getD (b.getD 0-c)⟩

def allMatch (P : Positions) (c : Candidate) (r : Nat) : Bool :=
  let X := P.map Prod.fst
  let valid := P.all fun ⟨u,v⟩ => u.all fun e =>
    Ndir v e.d == ContactOrder.level (ContactOrder.atBox (cl c) e.a) (ContactOrder.toNormal e.d.toNat)
  valid && allowed r X && viable r 9 [] X && test c.side r P &&
    decide ((List.range 9).map (fun i => unpackBox (bound c.side P i))=c.input) &&
    decide (rebuild c.side 9 P=cl c)

def verifyRecord (pair : ContactOrder.Word × Candidate) : Bool :=
  let (word,c) := pair
  let X := word.map entries
  let A := X.flatten
  let r := (A.filter (fun e => !(A.any (reversePair e)))).length
  let P := X.map fun u => (u,point (cl c) u)
  allMatch P c r && trial c.side r 9 P == survivor c


set_option maxHeartbeats 60000000
theorem part0 : ((ContactOrder.joined.drop 0).take 6).all verifyRecord=true := by
  decide +kernel

theorem part1 : ((ContactOrder.joined.drop 6).take 6).all verifyRecord=true := by
  decide +kernel

theorem part2 : ((ContactOrder.joined.drop 12).take 6).all verifyRecord=true := by
  decide +kernel

theorem part3 : ((ContactOrder.joined.drop 18).take 6).all verifyRecord=true := by
  decide +kernel

theorem part4 : ((ContactOrder.joined.drop 24).take 6).all verifyRecord=true := by
  decide +kernel

theorem part5 : ((ContactOrder.joined.drop 30).take 6).all verifyRecord=true := by
  decide +kernel

theorem part6 : ((ContactOrder.joined.drop 36).take 6).all verifyRecord=true := by
  decide +kernel

/-- An exact evaluation of the coordinate model against all terminal
pairs. The side data and direction words are the inputs of the test. -/
theorem verified42 : ∀x∈ContactOrder.joined,verifyRecord x=true := by
  have a : ContactOrder.joined =
    ((ContactOrder.joined.drop 0).take 6) ++
    ((ContactOrder.joined.drop 6).take 6) ++
    ((ContactOrder.joined.drop 12).take 6) ++
    ((ContactOrder.joined.drop 18).take 6) ++
    ((ContactOrder.joined.drop 24).take 6) ++
    ((ContactOrder.joined.drop 30).take 6) ++
    ((ContactOrder.joined.drop 36).take 6) := by rfl
  apply List.all_eq_true.mp
  rw [a]
  simp only [List.all_append,part0,part1,part2,part3,part4,part5,part6,Bool.and_self]

theorem twelve : (ContactOrder.joined.filter
    (fun z => verifyRecord z && survivor z.2)).length=12 := by
  have e : ContactOrder.joined.filter (fun z => verifyRecord z && survivor z.2)=
      ContactOrder.joined.filter (fun z => survivor z.2) := by
    apply List.filter_congr
    intro z i
    simp [verified42 z i]
  rw [e,←List.length_map (f:=Prod.fst)]
  exact ContactOrder.liveCount.2.1

#print axioms verified42
#print axioms twelve
end Readback
