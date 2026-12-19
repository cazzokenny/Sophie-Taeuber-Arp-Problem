import Plus.BorderFlux
open Poly Poly.Edge Rail20
open Cut20
namespace Border19
set_option maxHeartbeats 3300000
set_option linter.unusedSectionVars false
variable {p m : Nat} {s k t a b x y u v r z i j n w : Int} {ps ds : List Box} {q C D : Box} {c : Cell}
variable {up : Bool}


theorem firstLevel (h : ds≠[]) : ∃ q∈ds,∀ d∈ds,q.c≤d.c := by
  induction ds with
  | nil => contradiction
  | cons q l ih =>
    by_cases v : l=[]
    · subst l;exact ⟨q,by simp,by simp⟩
    obtain ⟨d,n,z⟩ := ih v
    by_cases e : q.c≤d.c
    · exact ⟨q,by simp,List.forall_mem_cons.mpr ⟨Int.le_refl _,fun t m => Int.le_trans e (z t m)⟩⟩
    exact ⟨d,List.mem_cons_of_mem _ n,List.forall_mem_cons.mpr ⟨by omega,z⟩⟩

def Single (q : Box) := q.ok ∧ 0<loss q

theorem bottomOnly (o : ∀ q∈ds,Single q) (min : ∀ q∈ds,y≤q.c) (x : Int) :
    agg (flow x y) ds=agg (fun d => seed d.c (d.e-d.c) d.b x y) ds := by
  induction ds with
  | nil => rfl
  | cons q l ih =>
    rw [List.forall_mem_cons] at o min
    have a := o.1.1.2.1;have b := min.1
    rw [agg,agg,ih o.2 min.2,flow,show seed q.d q.a (q.f-q.d) x y=0 by
      apply if_neg;omega,Int.sub_zero]

theorem bottomFits (o : ∀ q∈ds,Single q) (f : Stream u a b ds)
    (n : q∈ds) (min : ∀ d∈ds,q.c≤d.c) :
    q.c=u ∧ a≤q.e-q.c ∧ q.e-q.c<q.b ∧ q.b≤b := by
  have h : q.e-q.c<q.b := by
    have i := (o q n).1;have j := (o q n).2
    unfold Box.ok at i;unfold loss bot tip at j;omega
  have g (x : Int) (l : q.e-q.c≤x) (r : x<q.b) : q.c=u ∧ a≤x ∧ x<b := by
    have v := f x q.c;rw [bottomOnly o min] at v
    have j : 0<seed u a b x q.c := by
      rw [←v];exact aggPos n (fun d => by unfold seed;split <;> omega)
        (if_pos ⟨rfl,l,r⟩)
    unfold seed at j;split at j <;> omega
  have := g _ (Int.le_refl _) h;have := g (q.b-1) (by omega) (by omega);omega

theorem touching (f : Stream u a b ds) (l : a≤x) (r : x<b) :
    ∃ q∈ds,q.c=u ∧ q.e-q.c≤x ∧ x<q.b := by
  have h := f x u
  rw [seed,if_pos ⟨rfl,l,r⟩] at h
  apply Classical.byContradiction;intro e
  have i := (leAgg (F:=flow x u) (G:=fun _ => 0) (ps:=ds) (by
    intro d n
    have v : ¬(u=d.c ∧ d.e-d.c≤x ∧ x<d.b) :=
      fun w => e ⟨d,n,w.1.symm,w.2⟩
    dsimp only;unfold flow;rw [seed,if_neg v];unfold seed;split <;> omega)).1
  rw [aggZero] at i;omega

variable (H : Setup p m s k t ps)
include H

theorem linkProps (n : q∈exceptions ps) : q∈ps ∧ Single q ∧ k<q.b-q.a ∧ k<q.f-q.e := by
  have j : q∈ps ∧ ¬para q := by simpa [exceptions] using n
  have u := ok H j.1
  have w := (H.sign q j.1).resolve_left j.2
  exact ⟨j.1,⟨u,w⟩,large H j.1 (fun h => j.2 ((sortBox u).mpr (.inl h)))⟩

end Border19
