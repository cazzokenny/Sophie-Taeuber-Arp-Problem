import Plus.RailLevel
open Poly Poly.Edge Contact Fork
open Two20
namespace Rail20
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z : Int} {ps : List Box} {q C D : Box}

variable (H : Setting p s k t ps C D)
include H

def Reg (p : Nat) (s x : Int) := O p ((x:Rat)*(s:Rat)⁻¹)

omit H in
theorem regularSides (p : Nat) (s : Int) (h : 0<s) :
    Reg p s 0 ∧ Reg p s s ∧ Reg p s (-s) := by
  have v := Rat.intCast_pos.mpr h
  have a := Rat.mul_inv_cancel (s:Rat) (by grind)
  unfold Reg
  exact ⟨(O.zero p).change (by simp),(oneO p).change a.symm,
    (oneO p).neg.change (by rw [Rat.intCast_neg];grind)⟩

omit H in
theorem regularRows {L : List Row} {c : Rat} (l : Large p)
    (h : Parallel p 1 (-1) c L) (d : ¬O p c) :
    ∀ r∈L,O p r.lo ∧ O p r.hi := by
  classical
  let w := fun x : Rat => if O p x then (0:Rat) else x
  have y := h.flux w
  have z : (p:Rat)*total L (score w)=0 := by
    have a : w 1=0 := if_pos (oneO _)
    have b : w (-1)=0 := if_pos (oneO _).neg
    rw [a,b] at y;grind
  have f (K : List Row) (m : ∀ r∈K,r∈L) :
      0≤(p:Rat)*total K (score w) ∧
      ((p:Rat)*total K (score w)=0 → ∀ r∈K,O p r.lo ∧ O p r.hi) := by
    induction K with
    | nil => simp [nil];decide
    | cons r K ih =>
      rw [List.forall_mem_cons] at m
      obtain ⟨a,b⟩ := ih m.2
      obtain ⟨u,v⟩ := h.slabs _ m.1
      have e := O.shift (heights l h d _ m.1).1
      rw [cons,Rat.mul_add,List.forall_mem_cons]
      by_cases i : O p r.lo
      · have j := e.mp i
        have t : score w r=0 := by simp [score,w,i,j];grind
        rw [t];grind
      have j := mt e.mpr i
      have t : (p:Rat)*score w r=3 := by
        simp only [score,w,if_neg j,if_neg i,u];unfold Row.h at v;grind
      rw [t];grind
  exact (f L (fun _ i => i)).2 z

omit H in
theorem movingScore (g : EqualGrid s p ps) (m : q∈ps) (h : moves q) :
    score id (tile s q .y)≠0 := by
  have v := Rat.inv_pos.mpr (Rat.intCast_pos.mpr g.side)
  have a := g.ok _ m;unfold Box.ok at a
  have y := (goodTile g m).pos .y
  have j : (tile s q .y).v=0 ∧ 0<(tile s q .y).u := by
    have z : Two20.upper (mirror q)=Two20.lower (mirror q) ∧ 0<Two20.upper (mirror q) := by
      simp only [Two20.upper,Two20.lower,mirror,moves,alongX,alongZ] at h ⊢;omega
    have t := Rat.mul_pos (Rat.intCast_pos.mpr z.2) v
    simp [tile,number,axes,row,←z.1];grind
  have f := Rat.mul_pos j.2 y
  have b : score id (tile s q .y)=(tile s q .y).u*(tile s q .y).h := by
    simp only [score,Row.h,j.1,id];grind
  rw [b];grind

theorem endpoints (l : Large p) (m : q∈ps) (h : moves q) : Reg p s q.c ∧ Reg p s q.d := by
  have d := (denominator l.prime l.lower H.g H.e).2.2.1
  obtain ⟨L,a,b⟩ := parallelGrid l H.g H.e (capValue H.g H.e H.cap).2
  have i := Rat.intCast_pos.mpr H.g.side
  have j := Rat.mul_inv_cancel (s:Rat) (by grind)
  have u : (tile s C .y).hi=1 := by simp [tile,number,axes,row,mirror,H.top,j]
  have v : (tile s D .y).lo= -1 := by
    simp [tile,number,axes,row,mirror,H.base,Rat.intCast_neg];grind
  rw [u,v] at a
  exact regularRows l a d _ (b q m ((sortBox (H.g.ok _ m)).mpr (.inl h)) (movingScore H.g m h))
end Rail20
