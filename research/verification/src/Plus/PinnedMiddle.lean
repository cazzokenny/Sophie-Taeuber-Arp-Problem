import Plus.BorderNecessary
import Plus.FitResult
open Contact hiding side
open Rect
open Split20 Fit20
namespace Pinned19
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
variable {p m n : Nat} {d s k i j a b : Int} {e v : Box} {xs ys zs us vs : List Box}
  {q C D : Poly.Box} {ps : List Poly.Box} {X Y x y h w : Rat}


/-- In the completed (x+s,z+s) square the entire top row is C.
Transpose a corner construction and reflect to put its clip at the
lower right. This also fixes the direction of its first cut. -/
def wide (p m : Nat) := width p (m+1)
def crown (p m : Nat) : Box := ⟨0,side p,wide p m,side p⟩
def turn (S : Rat) (v : Box) : Box := ⟨S-v.t,S-v.b,v.l,v.r⟩
def middle (p m : Nat) (xs : List Box) := crown p m::xs.map (turn (side p))
def Filling (p m : Nat) (xs : List Box) := Column (amount p) 2 (m+1) (wide p m) (side p) xs

theorem lengths (r : p=3*m+2) (l : 3≤m) :
    2<wide p m ∧ 2<side p-wide p m ∧ side p-wide p m=width p 1 ∧
    side p*(side p-wide p m)=amount p+2 := by
  obtain ⟨a,b,i,j⟩ := scales r l
  have t := weightEq p 1
  rw [show ((1:Nat):Rat)=1 by decide,Rat.one_mul] at t
  have u : wide p m*side p=((m:Rat)+1)*amount p+2 := by rw [wide,weightEq,Rat.natCast_add,show ((1:Nat):Rat)=1 by decide]
  have h : side p-wide p m=width p 1 := Peel.canc b (by grind)
  have z := Rat.mul_pos (Rat.natCast_pos.mpr (show 0<m by omega)) a
  exact ⟨Peel.small b (by grind),Peel.small b (by grind),h,by grind⟩

theorem existsFilling (r : p=3*m+2) (l : 3≤m) : ∃ xs,Filling p m xs := by
  obtain ⟨a,b,_⟩ := scales r l
  have u := (lengths r l).1
  exact columns a (by decide : (0:Rat)<2) (by grind) b (by omega) (weightEq p (m+1))

theorem turnSum (xs : List Box) (x : Rat) (f g : Rat → Rat) :
    total (xs.map (turn x)) (weight f g) = total xs (weight g (fun z => -f (x-z))) := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    rw [List.map_cons,cons,cons,ih];simp only [weight,turn];grind

theorem completes (c : Filling p m xs) : cover (middle p m xs) (side p) (side p) := by
  intro f g
  unfold Filling at c
  rw [middle,cons,turnSum,c.moment]
  simp only [crown,weight];grind

theorem frame (r : p=3*m+2) (l : 3≤m) (c : Filling p m xs) : Fit20.Core p m (middle p m xs) := by
  have a := (scales r l).2.2.1
  obtain ⟨i,j,_,h⟩ := lengths r l
  have z := completes c
  unfold Filling at c
  refine ⟨by rw [middle,List.length_cons,List.length_map,c.boxes.1],z,?_⟩
  obtain ⟨ys,v,e,f,g⟩ := separateTip (w:=side p) c (by grind) (by grind) a
  refine ⟨[],ys.map (turn (side p)),crown p m,turn (side p) v,
    by simp [middle,e],?_,?_,?_⟩
  · intro d k
    rw [List.nil_append] at k
    obtain ⟨d1,f1,rfl⟩ := List.mem_map.mp k
    have := f _ f1
    simp only [Fit20.strip,normal,Split20.inside,Box.w,Box.h,turn] at this ⊢;grind
  · simp only [upper,crown,Split20.inside,Box.w,Box.h];grind
  simp only [lower,Fit20.tip,Split20.inside,Box.w,Box.h,turn] at g ⊢;grind

end Pinned19
