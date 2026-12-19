import Matched000
open Batch79 Pack104 Chart99 Case101 Check102 Filter106
namespace Controls106
set_option maxHeartbeats 3200000

def acceptsData (B : DB) (p : Ticket) := match p with
  | .area t => testInput B Matched000.item t
  | _ => false

def selected (f : Nat → Bool) :=
  acceptsData (retain (localBank Swift005.records) f) (.area Matched000.data)

theorem small (f : Nat → Bool) :
    selected f=true ↔ f 10807=true ∧ f 10808=true := by
  let z : Disk := ⟨Matched000.item.r,Matched000.item.k,(0,0),[],[]⟩
  have t (B : DB) : testInput B Matched000.item Matched000.data =
      single B [] [] z Matched000.item.X (.area Matched000.data) := by
    simp only [testInput,single,z]
    cases decodeTrace Matched000.data <;> rfl
  change testInput (retain (localBank Swift005.records) f) Matched000.item Matched000.data=true ↔ _
  rw [t,singleIff,←t,Matched000.matched,Matched000.uses]
  simp

theorem expected :
    selected (fun _ => true)=true ∧ selected (fun i => i==10807)=false ∧
    selected (fun i => i==10808)=false ∧ selected (fun _ => false)=false := by
  refine ⟨(small _).mpr (by decide +kernel),?_,?_,?_⟩ <;>
    apply Bool.eq_false_iff.mpr <;> rw [Ne,small] <;> decide +kernel

theorem malformed :
    requests (.area [])=[] ∧
    testInput (localBank Swift005.records) Matched000.item []=false :=
  by decide +kernel

#print axioms expected
#print axioms malformed
open Five Poly
def fingerprint (e : Sparse97.Entry) :=
  e.factors.map fun z =>
    (z.1,z.2.length,(List.range z.1).map (fun j : Nat => hom (j:Int) 1 z.2 % (z.1:Int)),
      hom 1 0 z.2 % (z.1:Int))

theorem residues :
    fingerprint Swift005.base0 = [(5,14,[4,1,3,3,4],3)] ∧
    fingerprint Swift005.base1 = [(5,14,[4,4,1,3,4],3)] ∧
    ids Swift005.records = [10807,10808] :=
  by decide +kernel

#print axioms residues
end Controls106
