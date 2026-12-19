import EquationSet
namespace Sparse97
set_option maxHeartbeats 1600000

structure Entry where
  ids : List Nat
  equations : List (List Int)
  strict : List Int
  projection : Nat
  steps : List Command
  factors : List Prime98.Factor
  deriving Repr

def Entry.proof (e : Entry) : Certificate :=
  ⟨e.steps, if e.strict.isEmpty then atom e.projection else affine e.ids e.strict,
    e.factors,!e.strict.isEmpty⟩

def Entry.P (e : Entry) := rows e.ids e.equations
def Entry.accept (e : Entry) := certify e.P e.proof
def Solution (e : Entry) (x : Point) :=
  (∀a∈e.equations,scalar a (triangle (variables e.ids x))=0) ∧
  (e.strict≠[] → 0<scalar e.strict (variables e.ids x))

theorem rejectEntry {e : Entry} (v : e.accept=true) (x : Point) : ¬Solution e x := by
  intro h
  apply system x (I:=e.ids) (A:=e.equations) (c:=e.proof) v _ h.1
  intro g
  simp only [Entry.proof,Bool.not_eq_true',List.isEmpty_eq_false_iff] at g
  simp only [Entry.proof,if_neg (show ¬e.strict.isEmpty=true by simpa using g),affineVal]
  exact h.2 g

def commands : Nat → List Int → Option (List Command × List Int)
 | 0,L => some ([],L)
 | n+1,i::j::t => do
   let (a,l) ← commands n t
   return ((i,j.toNat)::a,l)
 | _,_ => none

def listN (n : Nat) (l : List Int) : Option (List Int × List Int) := do
 let a := l.take n
 guard (a.length==n)
 return (a,l.drop n)

def blocks (width : Nat) : Nat → List Int → Option (List (List Int) × List Int)
 | 0,L => some ([],L)
 | n+1,L => do
   let (h,r) ← listN width L
   let (t,s) ← blocks width n r
   return (h::t,s)

def readFactors : Nat → List Int → Option (List Prime98.Factor)
 | 0,[] => some []
 | n+1,p::d::L => do
   let (t,l) ← listN d.toNat L
   return (p.toNat,t)::(← readFactors n l)
 | _,_ => none

def parseEntry : List Int → Option Entry
 | m::k::d::j::n::b::L => do
   let r := m.toNat
   let (perm,A) ← listN r L
   let (eqs,B) ← blocks ((r+1)*(r+2)/2) k.toNat A
   let (strict,C) ← listN d.toNat B
   let (seq,D) ← commands n.toNat C
   let factors ← readFactors b.toNat D
   return ⟨perm.map Int.toNat,eqs,strict,j.toNat,seq,factors⟩
 | _ => none

#print axioms rejectEntry
end Sparse97
