import Branches
open Batch79 Linear78
namespace Trim107

theorem parts (z : Disk) : (entire z).length =
    ((List.range (roots z).length).map fun j => (part z j).length).sum := by
  rw [branches,List.length_flatMap]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp only [List.length_map] at hi
    simp [part,List.getElem?_eq_getElem hi]

theorem atRoot {z : Disk} {j n : Nat} {ps : List Proof}
    (h : checked z j n ps=true) : (part z j).length=n :=
  of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1

theorem directSize {z : Disk} {n : Nat} {ps : List Proof}
    (h : (decide ((entire z).length=n) &&
      accepts 0 z.r z.k (entire z) ps)=true) : (entire z).length=n :=
  of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1

def volume (l : List Disk) := (l.flatMap entire).length

theorem volumeCons (z : Disk) (l : List Disk) :
    volume (z::l)=(entire z).length+volume l := by
  simp [volume]

theorem volumeNil : volume []=0 := rfl

theorem remove (l a : List Disk) :
    volume l=volume (l.filter (fun z => !a.contains z))+
      volume (l.filter (fun z => a.contains z)) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    cases h : a.contains z <;>
      simp only [List.filter_cons,h,Bool.not_true,Bool.not_false,Bool.false_eq_true,
        if_true,if_false,volumeCons] <;> omega

#print axioms parts
#print axioms remove
end Trim107
