import Plus.More67VK254744_254741
import Plus.More67VK254744_254742
import Plus.More67VK254744_254743
import Plus.More67VK289779_289776
import Plus.More67VK289779_289777
import Plus.More67VK289779_289778
import Plus.More67VK716677_716674
import Plus.More67VK716677_716675
import Plus.More67VK716677_716676
import Plus.More67VK833152_833149
import Plus.More67VK833152_833150
import Plus.More67VK833152_833151
import Plus.More67VK1198076_1198073
import Plus.More67VK1198076_1198074
import Plus.More67VK1198076_1198075
import Plus.More67VK1575863_1575860
import Plus.More67VK1575863_1575861
import Plus.More67VK1575863_1575862
import Plus.More67VK1657303_1657300
import Plus.More67VK1657303_1657301
import Plus.More67VK1657303_1657302
import Plus.More67VK1692338_1692335
import Plus.More67VK1692338_1692336
import Plus.More67VK1692338_1692337
namespace More67
set_option maxHeartbeats 12000000
set_option maxRecDepth 7000
def startClear (k : Nat) :=
  firstEight k (k-3) ∧ firstEight k (k-2) ∧ firstEight k (k-1)

theorem clearance {d : Narrow.Row} (h : d∈Narrow.rows) :
    ∃ k : Nat,d.k=k ∧ 4≤k ∧ startClear k := by
  simp only [Narrow.rows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨254744,rfl,by decide,eight254744_254741,eight254744_254742,eight254744_254743⟩
  · exact ⟨289779,rfl,by decide,eight289779_289776,eight289779_289777,eight289779_289778⟩
  · exact ⟨716677,rfl,by decide,eight716677_716674,eight716677_716675,eight716677_716676⟩
  · exact ⟨833152,rfl,by decide,eight833152_833149,eight833152_833150,eight833152_833151⟩
  · exact ⟨1198076,rfl,by decide,eight1198076_1198073,eight1198076_1198074,eight1198076_1198075⟩
  · exact ⟨1575863,rfl,by decide,eight1575863_1575860,eight1575863_1575861,eight1575863_1575862⟩
  · exact ⟨1657303,rfl,by decide,eight1657303_1657300,eight1657303_1657301,eight1657303_1657302⟩
  · exact ⟨1692338,rfl,by decide,eight1692338_1692335,eight1692338_1692336,eight1692338_1692337⟩
end More67
