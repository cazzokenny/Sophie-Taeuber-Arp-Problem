import ReduceRows
namespace Sparse97
set_option maxHeartbeats 1600000
/- Two negative opcodes select an original equation. The others combine
earlier consequences. No completeness assertion about the family of
leading monomials is needed. -/
abbrev Command := Int × Nat
def fetch (B : Rows) (i : Nat) := B[i]?.getD []

def step (P B : Rows) (c : Command) :=
 let j := c.2
 let q := if c.1<0 then fetch P j else
   pairRow (fetch B (B.length-1-c.1.toNat)) (fetch B (B.length-1-j))
 if c.1 = -2 then q else normal B q

def run (P : Rows) : List Command → Rows → Rows
 | [],B => B
 | c::cs,B => run P cs (step P B c::B)

variable {x : Point} {P B : Rows} {z : Rat} {a : Frac}

theorem fetchZero (b : zeroAt x B) (i : Nat) : val x (fetch B i)=0 := by
  unfold fetch
  cases e : B[i]? with
  | none => rfl
  | some p => exact b _ (List.mem_of_getElem? e)

theorem stepZero (p : zeroAt x P) (b : zeroAt x B) (c : Command) :
    val x (step P B c)=0 := by
  unfold step
  dsimp only
  split
  · split
    · exact fetchZero p _
    exact pairZero (fetchZero b _) (fetchZero b _)
  apply normalZero b
  split
  · exact fetchZero p _
  exact pairZero (fetchZero b _) (fetchZero b _)

theorem runZero (p : zeroAt x P) (b : zeroAt x B) (cs : List Command) :
    zeroAt x (run P cs B) := by
  induction cs generalizing B with
  | nil => exact b
  | cons c cs ih =>
    apply ih
    exact List.forall_mem_cons.mpr ⟨stepZero p b c,b⟩

def chain (P : Rows) (cs : List Command) := run P cs []

theorem chainZero (p : zeroAt x P) (cs : List Command) : zeroAt x (chain P cs) :=
  runZero p (by simp [zeroAt]) cs

#print axioms chainZero
end Sparse97
