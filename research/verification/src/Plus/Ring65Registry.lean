import Plus.Ring65LawP1
import Plus.Ring65LawP2
import Plus.Ring65LawP3
import Plus.Ring65LawT1
import Plus.Ring65LawT2
import Plus.Ring65LawT3
import Plus.Ring65LawT4
import Plus.Ring65LawT5
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

inductive Shape where
  | P1 | P2 | P3 | T1 | T2 | T3 | T4 | T5
  deriving DecidableEq, Repr
open Shape

def masks : Shape → List Flags
  | P1 => signsP1
  | P2 => signsP2
  | P3 => signsP3
  | T1 => signsT1
  | T2 => signsT2
  | T3 => signsT3
  | T4 => signsT4
  | T5 => signsT5
def run (s : Int) (k : Nat) : Shape → Flags → Prop
  | P1 => branchP1 s k
  | P2 => branchP2 s k
  | P3 => branchP3 s k
  | T1 => branchT1 s k
  | T2 => branchT2 s k
  | T3 => branchT3 s k
  | T4 => branchT4 s k
  | T5 => branchT5 s k
def catalogue : List Shape := [P1,P2,P3,T1,T2,T3,T4,T5]
def registry : List (Shape × Flags) :=
  catalogue.flatMap (fun t => (masks t).map (fun z => (t,z)))

theorem member (i : Shape) (z : Flags) : (i,z)∈registry ↔ z∈masks i := by
  have m : i∈catalogue := by cases i <;> decide
  simp only [registry,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨t,_,l,u,rfl,rfl⟩;exact u
  exact fun h => ⟨i,m,z,h,rfl,rfl⟩

theorem counts : catalogue.map (fun j => (masks j).length)=[9,11,12,10,9,10,11,9] := by decide
theorem total : registry.length=81 := by decide
set_option maxRecDepth 16000 in
theorem distinct : registry.Nodup := by decide +kernel

def Possible (s : Int) (k : Nat) := ∃i z,(i,z)∈registry ∧ run s k i z

theorem toPossible {i : Shape} (h : ∃z∈masks i,run s k i z) : Possible s k := by
  obtain ⟨z,t,u⟩ := h
  exact ⟨i,z,(member _ _).mpr t,u⟩

theorem branchOf (h : Eight (System s k)) : Possible s k := by
  cases h with
  | para1 h => exact toPossible (i:=P1) (reduceP1 h)
  | para2 h => exact toPossible (i:=P2) (reduceP2 h)
  | para3 h => exact toPossible (i:=P3) (reduceP3 h)
  | trap1 h => exact toPossible (i:=T1) (reduceT1 h)
  | trap2 h => exact toPossible (i:=T2) (reduceT2 h)
  | trap3 h => exact toPossible (i:=T3) (reduceT3 h)
  | trap4 h => exact toPossible (i:=T4) (reduceT4 h)
  | trap5 h => exact toPossible (i:=T5) (reduceT5 h)

theorem eightyOne (u : Narrow04.Index k) (g : Dissection s k ps)
    (b : Division (hex s) qs) (j : Joins ps qs) (l : 2≤qs.length) (h : qs.length≤5) :
    qs.length=5 ∧ Possible s k := by
  have t := reduction u g b j l h
  exact ⟨t.1,branchOf t.2⟩
#print axioms distinct
#print axioms eightyOne

end Ring65
