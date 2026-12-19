import K7D004
import K7D005
import K7D006
import K7D007
import K7D008
import K7D009
import K7D010
import K7D048
import K7D049
import K7D050
import K7D051
import K7D052
import LeafCover
open Polygon72 Rename79 Batch79 Rebuild77 Linear78
namespace Leaf89
set_option maxHeartbeats 8000000
def Invalid (z : Disk) := ∀s : Int,0<s → ∀X∈entire z,¬Possible s z.r z.k X

theorem fromDirect {z : Disk} (q : Direct z) : Invalid z := by
  intro s h X m g
  obtain ⟨p,t⟩ := q X m
  exact reject ⟨h,Or.inl rfl⟩ t (forget g)

theorem clear : ∀z∈disks,Invalid z := by
  intro z m
  simp only [disks,List.mem_cons,List.mem_nil_iff,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fromDirect Cases79.K7D004.clear
  · exact fromDirect Cases79.K7D005.clear
  · exact fromDirect Cases79.K7D006.clear
  · exact fromDirect Cases79.K7D007.clear
  · exact fromDirect Cases79.K7D008.clear
  · exact fromDirect Cases79.K7D009.clear
  · exact fun _ h => Cases79.K7D010.clear h
  · exact fromDirect Cases79.K7D048.clear
  · exact fromDirect Cases79.K7D049.clear
  · exact fromDirect Cases79.K7D050.clear
  · exact fromDirect Cases79.K7D051.clear
  · exact fromDirect Cases79.K7D052.clear
#print axioms clear
end Leaf89
