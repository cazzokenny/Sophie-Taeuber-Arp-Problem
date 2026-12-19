import Plus.Gate66RareP11000
import Plus.Gate66CaseP10101

/- Independent regression tests for the executable certificate predicates.
The proof of the three paper statements does not import this file. -/
namespace Controls66
open Gate66 Ring65
set_option maxHeartbeats 1800000

def w : Five := ⟨3,8,3,1,2⟩
def t : Packet := packetP11000 17 w
def ratios : Ratios := [(1593,3230)]
def witness (scale constant : Int) (inverse : Nat) : Cert :=
  ⟨6,scale,[⟨3230,[-1593],0,0⟩,⟨1615,[constant,-2136,-1428],23,inverse⟩]⟩
def ok := witness 10947264512 1728 14
def deferred : Cert := ⟨0,0,[]⟩

/-- The rejected ten-tile input gives equality in the first strict inequality.
The other three differences (right minus left) are 1, 10 and 2. -/
theorem geometric :
    passP10101 10=[⟨1,1,1,1,6⟩,⟨1,1,1,2,5⟩,⟨1,2,1,1,5⟩] ∧
    gateP10101 ⟨1,2,1,2,4⟩=false ∧ gateP11000 w=true := by decide +kernel

/-- An equal integer value cannot compensate for violation of the size bound. -/
theorem integerBound :
    fits ⟨0,0⟩ ⟨0,radix.natAbs-1⟩=true ∧
    fits ⟨0,0⟩ ⟨0,radix.natAbs⟩=false ∧
    fits ⟨0,0⟩ ⟨1,1⟩=false := by decide +kernel

/-- Drop the root, move its numerator, change the signed content, change
the constant coefficient, use a wrong inverse, or give too small a degree. -/
theorem altered :
    verifies 16 t ratios ok=true ∧
    verifies 16 t [] ok=false ∧
    verifies 16 t [(1594,3230)] ok=false ∧
    verifies 16 t ratios (witness 10947264513 1728 14)=false ∧
    verifies 16 t ratios (witness 10947264512 1729 14)=false ∧
    verifies 16 t ratios (witness 10947264512 1728 15)=false ∧
    verifies 9 t ratios ok=false := by decide +kernel

/-- The polynomial X^2+1 has a root modulo 5 and no root modulo 3. -/
theorem residues :
    testMod 5 1 1 [1,0]=false ∧ testMod 3 1 1 [1,0]=true := by decide +kernel

/-- Deferred input creates a membership obligation. A missing weight or
missing certificate also fails the batch test. -/
theorem listIntegrity :
    verifies 16 t ratios deferred=false ∧
    batch 16 (packetP11000 17) [] [w] [deferred]=false ∧
    batch 16 (packetP11000 17) [w] [w] [deferred]=true ∧
    batch 16 (packetP11000 17) [w] [] [deferred]=false ∧
    batch 16 (packetP11000 17) [w] [w] []=false := by decide +kernel

#print axioms geometric
#print axioms integerBound
#print axioms altered
#print axioms residues
#print axioms listIntegrity
end Controls66
