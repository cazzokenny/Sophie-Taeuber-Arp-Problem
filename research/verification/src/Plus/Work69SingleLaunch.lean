import Plus.Work69Anchor
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Dual69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Weave
variable {e r : Net45.Edge} {p' q' : Box}

theorem sameBottom (h : Pair s p v d w i) (u : v.y= -s) (t : w.y= -s) : v=w := by
  have l := (anchorBot h.ok h.sub h.first u).2.1
  have r := (anchorBot h.ok h.sub h.last t).2.1
  cases v;cases w;simp only [V.mk.injEq] at *;omega

theorem adjacentWall (h : Pair s p v d w i) (u : v.y= -s) (t : w.x=s) : v=w := by
  obtain ⟨_,b,f,_⟩ := anchorBot h.ok h.sub h.first u
  obtain ⟨i,j⟩ := anchorRight h.ok h.sub h.last t
  apply sameBottom h u
  unfold V.z at j;omega

theorem twoWalls (h : Pair s p v d w i) (u : v.y= -s) (t : w.z=s) : False := by
  obtain ⟨b,_,_,_,f⟩ := anchorBot h.ok h.sub h.first u
  obtain ⟨i,j⟩ := nextCorner h.sub h.last t
  have l := h.there (fun x => p.b≤x.x) (fun _ _ => near h.ok b i) (f i)
  omega

theorem threeWalls (h : Pair s p v d w i) (u : v.y= -s) (t : w.y=s) : False := by
  obtain ⟨b,_,_,f,_⟩ := anchorBot h.ok h.sub h.first u
  obtain ⟨i,j,k⟩ := opposite h.ok h.sub h.last t b
  have l := h.there (fun x => p.b≤x.x ∨ p.f≤x.z) (fun _ _ => across h.ok b i) f
  omega

theorem sidesHex (u : Launch s p v d) :
    v.y= -s ∨ v.x=s ∨ v.z=s ∨ v.y=s ∨ v.x= -s ∨ v.z= -s := by
  have l := (limits u.2.1).1
  have f := u.1
  simp only [touch,Deep,hex] at l f;omega

theorem undoEq (h : spin v=spin w) : v=w := by
  simpa only [undoSpin] using congrArg undo h

theorem atBottom (h : Pair s p v d w i) (u : v.y= -s) : v=w := by
  rcases sidesHex h.last with t|t|t|t|t|t
  · exact sameBottom h u t
  · exact adjacentWall h u t
  · exact (twoWalls h u t).elim
  · exact (threeWalls h u t).elim
  · exact (twoWalls h.swap.rot.rot (by simp only [spin];omega)
      (by simp only [spin,V.z];omega)).elim
  exact undoEq (adjacentWall h.swap.rot t (by simp only [spin];omega)).symm

theorem Pair.once (h : Pair s p v d w i) : v=w := by
  rcases sidesHex h.first with t|t|t|t|t|t
  · exact atBottom h t
  · exact undoEq (undoEq (undoEq (undoEq (undoEq
      (atBottom h.rot.rot.rot.rot.rot (by simp only [spin];omega))))))
  · unfold V.z at t
    exact undoEq (undoEq (undoEq (undoEq
      (atBottom h.rot.rot.rot.rot (by simp only [spin];omega)))))
  · exact undoEq (undoEq (undoEq (atBottom h.rot.rot.rot (by simp only [spin];omega))))
  · exact undoEq (undoEq (atBottom h.rot.rot (by simp only [spin];omega)))
  exact undoEq (atBottom h.rot t)
#print axioms Pair.once

end Dual69
