import WindowDomain
import RouteSafety
import RegionKeys
import MatchedRows
open Linear78 Search74 Rebuild77 Sparse97
open Poly Batch79 Motion94 Mirror95 Chart99 Case101 Check102 Pack104
namespace Filter106
set_option maxHeartbeats 90000000
set_option maxRecDepth 131072
variable {B : DB}

def eightDB (B : DB) := supply CombinedRows.records StillEight.mask B

theorem ready8 (h : Required StillEight.keys B) : Safe (eightDB B) :=
  supplement CombinedRows.verified.safe StillEight.verified h

theorem installed8 : Installed closed8 eightDB :=
  installKeys CombinedRows.verified accounting8 (by decide +kernel) (by decide +kernel)

theorem exactRequired (B : DB) :
    Required request8 (eightDB B) ↔ Required StillEight.keys B := by
  constructor
  · intro g i m e u
    apply g i
    · rw [←demand8.2.2 i,split8.2.2 i]
      exact List.mem_append_right _ m
    simp [eightDB,supply,(StillEight.verified.2.2 i).mpr m,u]
  · exact fun h i _ e u => ready8 h i e u

theorem exactBank (B : DB) :
    (Required request7 Close105.sevenDB ∧ Required request8 (eightDB B)) ↔
    Required StillEight.keys B :=
  ⟨fun g => (exactRequired B).mp g.2,fun h => ⟨Close105.total7,(exactRequired B).mpr h⟩⟩

theorem missing (i : Nat) (h : StillEight.mask.testBit i=true) : i∉ids CombinedRows.records :=
  absent i ((StillEight.verified.2.2 i).mp h)

theorem newMember {i : Nat} (g : i∈MostUsed.keys) :
    i∈Close105.Remaining8.keys ∧ i∈ids NewEight.records := by
  have u : MostUsed.mask &&& NewEight.mask=MostUsed.mask := by decide +kernel
  have h := congrArg (fun n : Nat => n.testBit i) u
  simp only [Nat.testBit_and,(MostUsed.verified.2.2 i).mpr g,Bool.true_and] at h
  have q := (NewEight.verified.count.2.2 i).mp h
  exact ⟨(Close105.Remaining8.verified.2.2 i).mp
    ((progress.2.2 i).mpr (List.mem_append_left _ q)),q⟩

theorem commonKeys : Installed MostUsed.keys eightDB :=
  installKeys CombinedRows.verified MostUsed.verified (by decide +kernel) (by decide +kernel)

theorem matchOne {X : Table} {z : Disk} {S : List Table} {A : List Input} {p : Ticket}
    (h : single (eightDB B) S A z X p=true) :
    single (localBank CombinedRows.records) S A z X p=true ↔
    ∀i∈requests p,i∈ids CombinedRows.records :=
  surviving CombinedRows.verified missing h

theorem ruleOne {X : Table} {z : Disk} {S : List Table} {A : List Input} {p : Ticket}
    (c : Case101.closed A) (w : X∉S) (h : single (eightDB B) S A z X p=true)
    (u : ∀i∈requests p,i∈ids CombinedRows.records) : Ruled z X :=
  localResult CombinedRows.verified missing c w h u

theorem commonCase {X : Table} {z : Disk} {S : List Table} {A : List Input} {p : Ticket}
    (c : Case101.closed A) (w : X∉S) (h : single (eightDB B) S A z X p=true)
    (u : ∀i∈requests p,i∈MostUsed.keys) : Ruled z X := by
  apply ruleOne c w h
  intro i m
  exact (domain i).mpr (Or.inl (List.mem_append_right _
    (List.mem_append_right _ (newMember (u i m)).2)))

theorem matchDisk {z : Disk} {S : List Table} {A : List Input} {ps : List Ticket}
    (h : diskOK (eightDB B) S A z ps=true) :
    diskOK (localBank CombinedRows.records) S A z ps=true ↔
    ∀i∈diskKeys ps,i∉StillEight.keys := by
  rw [survivesDisk missing h]
  simp [←fun i => StillEight.verified.2.2 i]

theorem localDisk {z : Disk} {S : List Table} {A : List Input} {ps : List Ticket}
    (h : diskOK (eightDB B) S A z ps=true)
    {r : Regions.Row} (m : r∈Regions.rows) (c : r∉Regions.active)
    (u : ∀i∈diskKeys ps,r.2.testBit i=true) :
    diskOK (localBank CombinedRows.records) S A z ps=true := by
  apply (matchDisk h).mpr
  intro i g v
  have w : (Regions.residual r).testBit i=true := by
    simp [Regions.residual,Nat.testBit_and,u i g,(StillEight.verified.2.2 i).mpr v]
  have t : Regions.residual r≠0 := fun e => by simp [e] at w
  exact c (List.mem_filter.mpr ⟨m,by simp [t]⟩)

def Needed (B : DB) := Pending CombinedRows.records StillEight.mask B basis8 Stabilizer8.cases

theorem byTrace (s : Seven Close105.sevenDB) (t : Needed B) :
    (∀k,Attainable k → 9≤k) ∧ Attainable 9 ∧
    ∀j : Int,0<j → (∃ps,Dissection (4788*j) 9 ps) ∧ (∃ps,Dissection (504*j) 9 ps) :=
  Checks96.minimum (passOrder Close105.safe7 s) (passPending CombinedRows.verified.safe t)

theorem eight (h : Required StillEight.keys B) (s : Eight (eightDB B)) :
    ¬Attainable 8 := Checks96.eight (passOrder (ready8 h) s)

/-- Only the eight-tile arithmetic remainder needs an outside table.
    Both geometric catalogs still need their complete matching witnesses. -/
theorem minimum (h : Required StillEight.keys B)
    (s : Seven Close105.sevenDB) (t : Eight (eightDB B)) :
    (∀k,Attainable k → 9≤k) ∧ Attainable 9 ∧
    ∀j : Int,0<j → (∃ps,Dissection (4788*j) 9 ps) ∧ (∃ps,Dissection (504*j) 9 ps) :=
  byTrace s (pendingOfBlocks StillEight.verified h t)

theorem byGroup (h : ∀r∈Regions.active,Regions.Todo r B)
    (s : Seven Close105.sevenDB) (t : Eight (eightDB B)) :
    (∀k,Attainable k → 9≤k) ∧ Attainable 9 := by
  have u := minimum (Regions.split.mpr h) s t
  exact ⟨u.1,u.2.1⟩

theorem original (h : Original StillEight.keys B)
    (s : Seven Close105.sevenDB) (t : Eight (eightDB B)) :
    (∀k,Attainable k → 9≤k) ∧ Attainable 9 := by
  have u := minimum (oldRule h) s t
  exact ⟨u.1,u.2.1⟩

theorem pointwise (h : Required StillEight.keys B)
    (s : LeftToCheck Close105.sevenDB basis7 Stabilizer7.cases)
    (t : LeftToCheck (eightDB B) basis8 Stabilizer8.cases) :
    (∀k,Attainable k → 9≤k) ∧ Attainable 9 := by
  have u := Checks96.minimum (checkRemaining Close105.safe7 s) (checkRemaining (ready8 h) t)
  exact ⟨u.1,u.2.1⟩

theorem sameTable (h : Outside CombinedRows.records B) (s : Seven B) (t : Eight B) :
    (∀k,Attainable k → 9≤k) ∧ Attainable 9 := by
  have u := both (ready CombinedRows.verified.safe h) s t
  exact ⟨u.1,u.2.1⟩

#print axioms minimum
#print axioms pointwise
#print axioms installed8
end Filter106
