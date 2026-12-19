import K8D701P0
import K8D701P1
import K8D701P2

open Linear78 Batch79
namespace Cases79.K8D701
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

open Cases79.K8D701Root

theorem clear : Direct layout := by
  apply assemble count
  intro i h
  by_cases e : i=0
  · subst i;exact ⟨_,_,Cases79.K8D701P0.batch⟩
  by_cases e : i=1
  · subst i;exact ⟨_,_,Cases79.K8D701P1.batch⟩
  by_cases e : i=2
  · subst i;exact ⟨_,_,Cases79.K8D701P2.batch⟩
  omega
#print axioms clear
end Cases79.K8D701
