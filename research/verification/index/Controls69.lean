import Plus.Work69Final
namespace Controls69
open Branch69 Crown69
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

theorem placements :
    choices.length=5 ∧ ⟨1,1,1,5,1⟩∈choices ∧ ⟨1,1,1,1,5⟩∈choices ∧
    ⟨2,2,2,2,1⟩∉choices ∧ ⟨5,1,1,1,2⟩∉choices := by decide +kernel
theorem twoNodes :
    cutY000 ⟨1,1,1,6,1⟩=true ∧ cutY000 ⟨1,1,1,6,2⟩=false ∧
    cutY000 ⟨1,1,4,3,1⟩=false ∧ cutY000 ⟨3,2,2,2,1⟩=true := by decide +kernel
theorem threeNodes :
    cutZ000 ⟨1,1,1,2,4⟩=true ∧ cutZ000 ⟨1,1,1,1,5⟩=false ∧
    cutZ000 ⟨2,2,1,3,1⟩=true ∧ cutZ000 ⟨1,1,2,2,3⟩=false := by decide +kernel
theorem projective :
    Five.Avoid [1,-6,3] 7 ∧ ¬ Five.Avoid [1,-6,3] 5 ∧
    ¬ Five.Avoid [0,1] 7 ∧ ¬ Five.Avoid [1,0] 7 := by decide +kernel
theorem ends :
    ¬ Rim69.arc 7 3 ⟨3,-7⟩ ∧ Rim69.arc 7 3 ⟨7,-7⟩ ∧ Rim69.arc 7 3 ⟨7,0⟩ ∧
    Rim69.arc 7 3 ⟨5,2⟩ ∧ ¬ Rim69.arc 7 3 ⟨4,3⟩ ∧ ¬ Rim69.arc 7 0 ⟨7,0⟩ := by
  unfold Rim69.arc
  decide +kernel
#print axioms placements
#print axioms twoNodes
#print axioms threeNodes
#print axioms projective
#print axioms ends
end Controls69
