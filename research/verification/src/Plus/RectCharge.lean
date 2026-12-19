import Plus.RectScale
open Contact Poly Peel
namespace Rect
set_option maxHeartbeats 900000
open Classical in
noncomputable def window (q : Nat) (a s c x : Rat) := if inside q a s x then x-c else 0
def cost (f : Rat → Rat) (e : Box) := (f e.r-f e.l)*e.w⁻¹
open Classical in
noncomputable def unit (q : Nat) (a s : Rat) (e : Box) : Rat := if full q a s e then 1 else 0

variable {q m : Nat} {a s c t : Rat} {ts : List Box} {e : Box}
theorem counted (q : Nat) (a s : Rat) (ts : List Box) :
    total ts (unit q a s)=(count q a s ts:Rat) := by
  classical
  induction ts with
  | nil => simp [count,kept,nil]
  | cons e es ih =>
    simp only [count,kept,List.filter_cons,decide_eq_true_eq,cons,unit] at ih ⊢
    split
    · rw [List.length_cons,Rat.natCast_add,show ((1:Nat):Rat)=1 by decide];grind
    · grind

theorem noJump (h : e.ok) (u : ¬crosses q a s e) :
    cost (window q a s c) e=unit q a s e := by
  unfold cost window unit
  by_cases g : full q a s e
  · rw [if_pos g,if_pos g.1,if_pos g.2,show e.r-c-(e.l-c)=e.w by unfold Box.w;grind]
    exact Rat.mul_inv_cancel _ (Box.nz h)
  have l : ¬inside q a s e.l := fun p => u ⟨.inl p,g⟩
  have r : ¬inside q a s e.r := fun p => u ⟨.inr p,g⟩
  rw [if_neg g,if_neg l,if_neg r];grind

theorem delta (h : inside q a s c) (x : Rat) : small q (window q a s c x) s := by
  unfold window
  split
  · rename_i v;exact v.diff h
  exact small.zero _ _

theorem nextEdge (p : IsPrime q) (v : valid ts) :
    (∀ e∈ts, ¬crosses q a s e) ∨
    ∃ d∈ts, crosses q a s d ∧ ∀ e∈ts, crosses q a s e → small q d.w e.w := by
  induction ts with
  | nil => exact Or.inl (by simp)
  | cons e es ih =>
    have u : valid es := fun t h => v _ (by simp [h])
    have k := Box.nz (v e (by simp))
    rcases ih u with none|⟨t,h,ct,r⟩
    · by_cases z : crosses q a s e
      · exact Or.inr ⟨e,by simp,z,by
          intro d hd cd
          rcases List.mem_cons.mp hd with rfl|w
          · exact small.refl _ k
          · exact False.elim (none d w cd)⟩
      · exact Or.inl (List.forall_mem_cons.mpr ⟨z,none⟩)
    have n := Box.nz (u t h)
    by_cases z : crosses q a s e ∧ ¬small q t.w e.w
    · refine Or.inr ⟨e,by simp,z.1,?_⟩
      intro d hd cd
      rcases List.mem_cons.mp hd with rfl|w
      · exact small.refl _ k
      · exact (small.swap p z.2 n k).trans (r _ w cd) n
    · refine Or.inr ⟨t,by simp [h],ct,?_⟩
      intro d hd cd
      rcases List.mem_cons.mp hd with rfl|w
      · exact Classical.byContradiction fun x => z ⟨cd,x⟩
      · exact r _ w cd

/-- Compress a whole constant run into the ratio of two consecutive
crossing scales. No bound on rational denominators is assumed. -/
theorem advance (p : IsPrime q) (v : valid ts) (nz : s≠0) (hc : inside q a s c)
    (out : total ts (cost (window q a s c))= -(m:Rat))
    (positive : 0<m+count q a s ts) :
    ∃ w : Rat, w≠0 ∧ small q s w ∧ count q a s ts<count q a w ts ∧
       small q (((m+count q a s ts:Nat):Rat)*w) s := by
  have id := counted q a s ts
  rcases nextEdge (a:=a) (s:=s) p v with z|⟨d,hd,cd,sm⟩
  · have f := sumEq ts (cost (window q a s c)) (unit q a s)
      (fun e he => noJump (v _ he) (z _ he))
    have r := Rat.natCast_pos.mpr positive
    rw [Rat.natCast_add] at r;grind
  obtain ⟨l,r⟩ := grows p v nz hd cd
  refine ⟨d.w,Box.nz (v _ hd),l,r,?_⟩
  let g := fun e => (d.w*s⁻¹)*(unit q a s e-cost (window q a s c) e)
  have h : O q (total ts g) := by
    apply O.totalList
    intro e he
    by_cases b : crosses q a s e
    · have k := (delta hc e.r).sub (delta hc e.l)
      have w := sm _ he b
      apply (O.mul k w).neg.change
      unfold g cost unit
      rw [if_neg b.2];grind
    · apply (O.zero _).change
      unfold g
      rw [noJump (v _ he) b];grind
  unfold g at h
  rw [times,minus,out,id] at h
  apply h.change;rw [Rat.natCast_add];grind
#print axioms advance
end Rect
