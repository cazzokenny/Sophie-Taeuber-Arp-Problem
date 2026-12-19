import Poly.Cells
namespace Poly
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
def tNine4788 : List Box := [
  ⟨-2394,4788,-2261,-1197,-4655,3591⟩,
  ⟨1764,4788,-4788,-2261,-3024,2527⟩,
  ⟨-2394,1764,-4788,-2261,-4788,-497⟩,
  ⟨-4788,-2394,-2394,1995,-4788,-399⟩,
  ⟨-2394,1596,-1197,1995,-3591,399⟩,
  ⟨-1596,3990,-1197,1995,399,2793⟩,
  ⟨798,4788,-1197,3990,2793,4788⟩,
  ⟨-4788,798,1995,3363,-2793,4161⟩,
  ⟨-4788,798,3363,4788,-1425,4788⟩]
theorem certNine4788 : Perfect 4788 9 tNine4788 :=
  fromCert (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms certNine4788
end Poly
