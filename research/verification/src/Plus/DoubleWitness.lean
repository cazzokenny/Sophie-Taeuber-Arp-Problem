import Plus.DoublePrime
open Poly
namespace Fork
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def d : Int := 88566928
def rotateGroup (j : Nat) := (groups14[j]?.map Prod.snd |>.getD []).map (fun p => turns p 4)
def parents : List (Box × List Box) := [
  (⟨-7*d,-3*d,-4*d,7*d,-7*d,d⟩, rotateGroup 5),
  (⟨-d,7*d,-4*d,7*d,3*d,7*d⟩, rotateGroup 3),
  (⟨-6*d,-d,4*d,7*d,d,6*d⟩, rotateGroup 4),
  (⟨-3*d,7*d,-7*d,4*d,-7*d,3*d⟩, rotateGroup 0++rotateGroup 1++rotateGroup 2++rotateGroup 6)]
theorem perfect14 : Perfect (7*d) 14 (parents.flatMap Prod.snd) :=
  fromCert (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem witness14 : PieceData (7*d) 14 [3,3,1,7] 0 9 5 parents :=
  ofGroups perfect14 rfl rfl (by decide +kernel) (by decide +kernel)
#print axioms witness14
end Fork
