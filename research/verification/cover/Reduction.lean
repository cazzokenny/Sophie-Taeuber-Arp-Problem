import BasisSeven
import BasisEight
import BasisNine
import Stabilizer7
import Stabilizer8
import ShortLedger
import IntervalExamples
import Plus.SixFinal
import Plus.ContactKits

open Poly Search74 System75 Transfer76 Rebuild77 Batch79 Motion94 Mirror95
namespace Checks96
set_option maxHeartbeats 4800000
variable {k : Nat} {D : List Disk} {V : List Witness} {s : Int} {ps : List Box}

/-- The unresolved per-table obligation at seven or eight. -/
def SmallTask (k : Nat) (D : List Disk) (V : List Witness) :=
  ∀z∈D,z.k=k → ∀X∈entire z,X∉V.map Witness.X →
    (∃p,Linear78.verify 0 z.r k X p=true) ∨ Moves k X ∨
    ∀s : Int,0<s → ¬Possible s z.r k X

theorem smaller (actual : ∀{s : Int} {ps : List Box},Dissection s k ps →
    ∃z∈D,Admits s k ps z) (valid : V.all (test k)=true)
    (p : SmallTask k D V) : ¬Attainable k := by
  rintro ⟨s,ps,g⟩
  obtain ⟨z,m,v,X,i,n,a,_⟩ := actual g
  rcases p z m v X i (fun h => n (retrieved valid h)) with ⟨w,t⟩|b|e
  · exact Linear78.reject ⟨g.side,Or.inl rfl⟩ t (forget a)
  · exact n b
  exact e s g.side a

def Seven := SmallTask 7 basis7 Stabilizer7.cases
def Eight := SmallTask 8 basis8 Stabilizer8.cases

theorem seven (p : Seven) : ¬Attainable 7 := smaller reduceSeven Stabilizer7.sound p
theorem eight (p : Eight) : ¬Attainable 8 := smaller reduceEight Stabilizer8.sound p

theorem minimum (a : Seven) (b : Eight) :
    (∀k,Attainable k → 9≤k) ∧ Attainable 9 ∧
    ∀j : Int,0<j → (∃ps,Dissection (4788*j) 9 ps) ∧ (∃ps,Dissection (504*j) 9 ps) := by
  refine ⟨?_,⟨_,(nineMultiples 1 (by decide)).2⟩,nineMultiples⟩
  intro k e
  have y := SixTiles.lowerSeven e
  by_cases u : k=7
  · subst k;exact (seven a e).elim
  by_cases v : k=8
  · subst k;exact (eight b e).elim
  omega

def intervals := Intervals86.examples.map (fun t => (t.r,t.X))

/-- The actual remaining task. The source and all three lists of
already verified exceptional tables are fixed here. -/
def Nine := ∀z∈basis9,z.k=9 → ∀X∈entire z,X∉Short96.echoes →
    X∉Short96.remaining → (z.r,X)∉intervals →
    (∃p,Window80.accepted z.r X p=true) ∨ Moves 9 X ∨ Matches 9 X

theorem retained (p : Nine) : ContactOrder.Coverage := by
  intro s ps g j v _ _
  obtain ⟨z,m,t,X,i,n,l,P,_,o,c,_⟩ := reduceNine g
  have target : Window80.Target s := ⟨by have := g.side;omega,j,v⟩
  have h : Matches 9 X := by
    by_cases r0 : X∈Short96.remaining
    · exact Short96.transfer r0
    have q0 : (z.r,X)∉intervals := by
      intro e
      obtain ⟨a,u,w⟩ := List.mem_map.mp e
      have w0 := Prod.mk.inj w
      have imp := Intervals86.excluded a u target
      rw [w0.1,w0.2] at imp
      exact imp (forget l)
    rcases p z m t X i (fun h => n (Stabilizer9.excluded h)) r0 q0 with ⟨_,e⟩|b|v0
    · exact (Window80.valid target e (forget l)).elim
    · exact (n b).elim
    exact v0
  obtain ⟨u,w,qs,k0,y⟩ := save c (ContactOrder.placed g o).count h
  exact ⟨u,w,qs,Screen.composition o k0,y⟩

theorem nine (p : Nine) {s : Nat} (g : Dissection s 9 ps) :
    504≤s ∧ (s=504 → ∃t∈layouts,SameLayout ps t) :=
  ContactOrder.fromCoverage (retained p) g

open ContactOrder in
theorem classification (p : Nine) :
    (∀s : Nat,∀ps,Dissection s 9 ps → 504≤s ∧ (s=504 → ∃t∈layouts,SameLayout ps t)) ∧
    (∀ps∈layouts,Dissection 504 9 ps) ∧
    tags.Nodup ∧ tags.length=3 ∧ layouts.length=12 ∧
    (∀t∈layouts,tag t∈tags) ∧ (∀j∈tags,(layouts.filter (fun t => tag t == j)).length=4) ∧
    (∀t∈layouts,∀u∈layouts,samePieces t u ↔ tag t=tag u) ∧
    layouts.Pairwise (fun a b => ¬SameLayout a b) :=
  ⟨fun _ _ => nine p,layouts504.2.2,threeKits⟩

#print axioms minimum
#print axioms retained
#print axioms classification
end Checks96
