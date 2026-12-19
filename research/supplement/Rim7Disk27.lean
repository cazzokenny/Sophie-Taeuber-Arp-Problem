import Rim7Disk27P0
import Rim7Disk27P1
import Rim7Disk27P2
import Rim7Disk27P3
import Rim7Disk27P4
import Rim7Disk27P5
import Rim7Disk27P6

open Linear78 Batch79
namespace Section107.Rim7Disk27
set_option maxRecDepth 32768
set_option maxHeartbeats 1900000000

open Section107.Rim7Disk27Root

theorem clear : Direct layout := by
  apply assemble count
  intro i h
  by_cases e : i=0
  · subst i;exact ⟨_,_,Section107.Rim7Disk27P0.batch⟩
  by_cases e : i=1
  · subst i;exact ⟨_,_,Section107.Rim7Disk27P1.batch⟩
  by_cases e : i=2
  · subst i;exact ⟨_,_,Section107.Rim7Disk27P2.batch⟩
  by_cases e : i=3
  · subst i;exact ⟨_,_,Section107.Rim7Disk27P3.batch⟩
  by_cases e : i=4
  · subst i;exact ⟨_,_,Section107.Rim7Disk27P4.batch⟩
  by_cases e : i=5
  · subst i;exact ⟨_,_,Section107.Rim7Disk27P5.batch⟩
  by_cases e : i=6
  · subst i;exact ⟨_,_,Section107.Rim7Disk27P6.batch⟩
  omega
#print axioms clear
end Section107.Rim7Disk27
