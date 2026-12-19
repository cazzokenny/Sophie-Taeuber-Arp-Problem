import K8D700P0
import K8D700P1
import K8D700P2

open Linear78 Batch79
namespace Cases79.K8D700
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

open Cases79.K8D700Root

theorem clear : Direct layout := by
  apply assemble count
  intro i h
  by_cases e : i=0
  · subst i;exact ⟨_,_,Cases79.K8D700P0.batch⟩
  by_cases e : i=1
  · subst i;exact ⟨_,_,Cases79.K8D700P1.batch⟩
  by_cases e : i=2
  · subst i;exact ⟨_,_,Cases79.K8D700P2.batch⟩
  omega
#print axioms clear
end Cases79.K8D700
