import Plus.CrownPeel
namespace Count15
open Narrow Patch15 Strip
set_option maxHeartbeats 2700000
set_option linter.unusedSectionVars false
variable {p : Nat} {k R W L x y w m A r i j z a b s t : Int} {ps qs ts : List Key}

theorem boxRun {x y m : Int} {ts : List Key} (f : Frame p k R W L) (a : 0<x) (l : x≤W)
    (e : x*y=m*(L*p)) (g : Once (L*p) (.box x y) m ts) (d : ts.Nodup) :
    Run (L*p) x y m ts := by
  cases g with
  | col u v b _ h _ n g q =>
    have t := boxRun f u (by omega) h g (List.nodup_append.mp d).1
    exact prependX u v h n q d t
  | row u v b _ h _ n g q =>
    have t := boxRun f u l h g (List.nodup_append.mp d).1
    exact prependY u v n q d t
  | diag h b c i j g q =>
    exact endWalk (diagonal f a l h b c i j e d g q) (by omega)
  | boxY h =>
    obtain ⟨t,o⟩ := h.detect d
    exact endWalk t (by omega)
  | revY u v w _ c _ h => exact False.elim (backwards f l a u v w c h)
termination_by m.toNat
decreasing_by all_goals
  obtain ⟨_,r⟩ := restriction q (List.nodup_append.mp d).2.1
  rw [r] at n
  simp at n
  omega

/-- The original chain terminates at a unit trapezoid. One other unit box
    can be detached anywhere on the chain, including before the active box. -/
def Lead (A W m : Int) (ts : List Key) :=
  ∃ i b, Walk A i W b ∧
    (i=m-1 ∨ (i=m-2 ∧ ∃ d, W*d=A ∧ Key.box (W+d)∈ts))

theorem collect {m r : Int} {ts : List Key} (f : Frame p k R W L)
    (a : 0<m) (l : m≤k) (e : W*(2*r-W)=2*m*(L*p))
    (g : Once (L*p) (.trap W r) m ts) (d : ts.Nodup) :
    Lead (L*p) W m ts := by
  have pos := f.light.2.1
  cases g with
  | @peel _ _ z i j xs ys h u E n G Q =>
    obtain ⟨_,b,v,_⟩ := boxRun f pos (Int.le_refl _) E G (List.nodup_append.mp d).1
    refine ⟨i,b,v,?_⟩
    rcases (restriction Q).2 (List.nodup_append.mp d).2.1 with t|⟨b,w,t⟩
    · rw [t] at n;simp at n;omega
    rw [t] at n;simp at n
    exact .inr ⟨by omega,b,w,List.mem_append_right _ (by simp [t])⟩
  | @keep _ _ z i j xs ys h u E n G Q =>
    obtain ⟨t,w⟩ := restriction Q (List.nodup_append.mp d).2.1
    rw [w] at n;simp at n
    obtain ⟨v,b,H,jj⟩ := collect f h (by omega) E G (List.nodup_append.mp d).1
    rcases jj with h1|⟨_,z',t',m'⟩
    · exact ⟨v,b,H,.inr ⟨by omega,z,t,List.mem_append_right _ (by simp [w])⟩⟩
    have eq : z'=z := Int.eq_of_mul_eq_mul_left (by omega) (t'.trans t.symm)
    exact False.elim ((List.nodup_append.mp d).2.2 _ m' _ (by rw [w];exact List.mem_singleton_self _) (by rw [eq]))
  | base i j u v t => exact False.elim (f.noBase a l (f.fits a e) e ⟨_,_,u,v,i,by omega,t⟩)
  | trapY g => exact False.elim (f.noY l g.natural)
  | slope g => exact False.elim (f.noSloping (Int.le_refl _) g)
termination_by m.toNat
decreasing_by omega
end Count15
