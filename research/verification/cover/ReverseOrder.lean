import MirrorSites
import Preferred
open Poly hiding L R step
open HalfNet hiding start around
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72 Turn73 Search74
open System75 Transfer76 Rebuild77 Batch79 Rename79 Screening85
namespace Mirror95
set_option maxHeartbeats 3000000
variable {s : Int} {k r i j : Nat} {ps ys : List Box} {c b : Graph} {f h : V → Box}
variable {p q : Box} {v w : V} {vs : List V} {M : V → Word} {d : D}
local notation "flipB" => Trident.backwards


def orderB (r k : Nat) (ys : List Box) :=
  ((List.range k).map (revId r)).map (fun i => flipB (atId ys i))

theorem idTwice (r i : Nat) : revId r (revId r i)=i := by
  unfold revId
  grind

theorem idInj (r : Nat) : Function.Injective (revId r) := by
  intro a b e
  simpa only [idTwice] using congrArg (revId r) e

theorem ext (h : r≤i) : revId r i=i := by unfold revId;grind
theorem below (h : r≤k) (l : i<k) : revId r i<k := by
  unfold revId;grind

theorem backward (g : 4≤r) :
    (revId r j<r ∧ revId r i=(revId r j+1)%r) ↔ i<r ∧ j=(i+1)%r := by
  have s (x) (h : x<r) : (x+1)%r=if x+1=r then 0 else x+1 := by
    split
    · rename_i a;rw [a,Nat.mod_self]
    exact Nat.mod_eq_of_lt (by omega)
  have t : revId r j<r ↔ j<r := by unfold revId;grind
  constructor
  · rintro ⟨a,b⟩
    rw [s _ a] at b
    have l : i<r := by
      apply Classical.byContradiction;intro h
      rw [ext (by omega : r≤i)] at b
      split at b <;> omega
    rw [s _ l]
    unfold revId at *
    grind
  rintro ⟨a,b⟩
  rw [s _ a] at b
  have h : revId r j<r := t.mpr (by split at b <;> omega)
  rw [s _ h]
  unfold revId at *
  grind

theorem ordering (h : r≤k) (m : ys.length=k) : (ys.map flipB).Perm (orderB r k ys) := by
  have p : ((List.range k).map (revId r)).Perm (List.range k) := by
    apply permBy (mapOnce List.nodup_range (idInj r)) List.nodup_range
    intro x
    simp only [List.mem_range,List.mem_map]
    constructor
    · rintro ⟨i,b,rfl⟩;exact below h b
    exact fun b => ⟨_,below h b,idTwice _ _⟩
  have q := p.symm.map (fun i => flipB (atId ys i))
  rw [show (fun i => flipB (atId ys i))=flipB ∘ atId ys from rfl,
    ←List.map_map,allBoxes m] at q
  exact q

theorem atIndex (h : r≤k) (m : ys.length=k) (n : ys.Nodup) (e : p∈ys) :
    pos (orderB r k ys) (flipB p)=revId r (pos ys p) := by
  apply number ((ordering h m).nodup (mapOnce n inj))
  rw [orderB,List.getElem?_map,List.getElem?_map,List.getElem?_range (below h (sizePos m e)),
    Option.map_some,Option.map_some,idTwice,readPos e]

#print axioms backward
#print axioms atIndex
end Mirror95
