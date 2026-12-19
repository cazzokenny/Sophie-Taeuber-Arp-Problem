import TilesToPolys
open Linear78 Search74 System75 Rebuild77
namespace Chart99
open Sparse97 hiding scale times
set_option maxHeartbeats 1700000
variable {s : Int} {r k : Nat} {P : Positions} {d : MapData}
variable {L : List Form}

/-- The database can have arbitrary order. The identifier is used only
for lookup. Matching uses full polynomials including all coefficients. -/
abbrev DB := Nat → Option Entry
def Checked (B : DB) := ∀j e,B j=some e → e.accept=true

structure Leaf where
  key : Nat
  pos : Nat
  faces : List Face
  deriving Repr

def fits (X : Table) (k : Nat) (d : MapData) (L : List Form) (a : Leaf) (e : Entry) :=
  permutation e.ids &&
  a.faces.all (testFace X d L k) &&
  decide (a.faces.map (equation X d e.ids k)=e.P) &&
  (!e.proof.positive ||
    ((strict d X)[a.pos]?.any fun t => decide (encode e.ids t=e.proof.H)))

def link (B : DB) (X : Table) (k : Nat) (d : MapData) (L : List Form) (a : Leaf) :=
  (B a.key).any (fits X k d L a)

theorem noLeaf (cfg : Context s r k P d) (h : HoldsAll s (free s P d) L)
    {B : DB} (b : Checked B) {a : Leaf} (u : link B (P.map Prod.fst) k d L a=true) :
    False := by
  unfold link at u
  cases e : B a.key with
  | none => rw [e] at u;contradiction
  | some y =>
    rw [e] at u
    change fits _ _ _ _ _ _=true at u
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at u
    obtain ⟨⟨⟨p,t⟩,v⟩,z⟩ := u
    let x := point s (free s P d) y.ids
    have m : zeroAt x y.P := by
      rw [←v]
      intro f g
      obtain ⟨q,l,rfl⟩ := List.mem_map.mp g
      exact vanishes cfg p h (t q l)
    apply exclude (c:=y.proof) (b _ y e) _ m
    intro g
    rw [g] at z
    cases l : (strict d (P.map Prod.fst))[a.pos]? with
    | none => rw [l] at z;contradiction
    | some f =>
      rw [l] at z
      have w : encode y.ids f=y.proof.H := of_decide_eq_true z
      rw [←w]
      exact positiveValue cfg.positive p (strictValid cfg _ (List.mem_of_getElem? l))

#print axioms noLeaf
end Chart99
