import Matched000
import Matched001
import Matched002
import Matched003
import Matched004
import Matched005
import Matched006
import Matched007
import Matched008
import Matched009
import Matched010
import Matched011
import Matched012
import Matched013
import SignedTables
open Chart99 Case101 Pack104 Batch79 Search74 Motion94 Mirror95 Check102
namespace Filter106
set_option maxHeartbeats 240000000
set_option maxRecDepth 131072

def extra : List Input := [Matched000.item,
  Matched001.item,
  Matched002.item,
  Matched003.item,
  Matched004.item,
  Matched005.item,
  Matched006.item,
  Matched007.item,
  Matched008.item,
  Matched009.item,
  Matched010.item,
  Matched011.item,
  Matched012.item,
  Matched013.item]

theorem proved : Case101.closed extra := by
  unfold extra
  apply closedCons Matched000.verified
  apply closedCons Matched001.verified
  apply closedCons Matched002.verified
  apply closedCons Matched003.verified
  apply closedCons Matched004.verified
  apply closedCons Matched005.verified
  apply closedCons Matched006.verified
  apply closedCons Matched007.verified
  apply closedCons Matched008.verified
  apply closedCons Matched009.verified
  apply closedCons Matched010.verified
  apply closedCons Matched011.verified
  apply closedCons Matched012.verified
  apply closedCons Matched013.verified
  simp [Case101.closed]

theorem pairKeys : [Matched000.data,
  Matched001.data,
  Matched002.data,
  Matched003.data,
  Matched004.data,
  Matched005.data,
  Matched006.data,
  Matched007.data,
  Matched008.data,
  Matched009.data,
  Matched010.data,
  Matched011.data,
  Matched012.data,
  Matched013.data].map
    (fun l => requests (.area l)) = List.replicate 14 [10807,10808] := by
  simp only [List.map_cons,List.map_nil,
    Matched000.uses,
    Matched001.uses,
    Matched002.uses,
    Matched003.uses,
    Matched004.uses,
    Matched005.uses,
    Matched006.uses,
    Matched007.uses,
    Matched008.uses,
    Matched009.uses,
    Matched010.uses,
    Matched011.uses,
    Matched012.uses,
    Matched013.uses]
  rfl

def verifiedInputs := extra ++ SignedTables.all

theorem total : verifiedInputs.length=79 := by decide +kernel
theorem different : (verifiedInputs.map Input.X).Nodup := by decide +kernel

theorem verified : Case101.closed verifiedInputs := by
  intro a h
  rcases List.mem_append.mp h with l|r
  · exact proved a l
  exact SignedTables.verified a r

variable {B : DB} {k : Nat} {D : List Disk} {V : List Witness}
def LeftToCheck (B : DB) (D : List Disk) (V : List Witness) :=
  ∀z∈D,∀X∈entire z,X∉V.map Witness.X → listed verifiedInputs z.k z.r X=false →
    ∃p,single B (V.map Witness.X) Batch101.records z X p=true

theorem checkRemaining (b : Safe B) (a : LeftToCheck B D V) : Checks96.SmallTask k D V := by
  intro z m eq X i n
  subst k
  cases h : listed verifiedInputs z.k z.r X with
  | true => exact Or.inr (Or.inr fun _ s => ruled verified h s)
  | false =>
    obtain ⟨_,p⟩ := a z m X i n h
    rcases passItem b Batch101.all n p with w|w
    · exact Or.inl w
    exact Or.inr (Or.inr w)


#print axioms checkRemaining
#print axioms pairKeys
#print axioms different
end Filter106
