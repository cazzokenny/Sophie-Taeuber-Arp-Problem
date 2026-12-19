import Plus.Ring65Rotate
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

theorem Port.back (a : Port F v i j) : Port F v (rev j) (rev i) := by
  obtain ⟨⟨t,q⟩,d,⟨m,n,b⟩,h⟩ := a
  unfold Port Turn Fits
  rw [flipDir]
  refine ⟨⟨fun l => t (by simpa only [flipDir] using congrArg rev l.symm),Ne.symm q⟩,
    d,⟨n,m,?_⟩,h⟩
  simpa only [or_left_comm] using b

theorem Apart.swap (a : Apart v i w x j y) : Apart x j y v i w :=
  fun _ l r h b => a _ h b l r
theorem Apart.back (a : Apart v i w x j y) : Apart w (rev i) v y (rev j) x := by
  intro u l r h b
  apply a u
  · simpa only [flipDir] using backward r
  · simpa only [flipDir] using backward l
  · simpa only [flipDir] using backward b
  · simpa only [flipDir] using backward h

theorem Rows.roll (r : Rows s k i j d f) : Rows s k j d f i := by
  obtain ⟨_,_,_,_,_,a⟩ := r
  exact ⟨_,_,_,_,_,a.land,a.b,a.c,a.z,a.a,a.bc,a.cz,a.za,a.ab,a.pb,a.pc,a.pz,a.pa,a.bz,a.ac.swap⟩

theorem Rows.reverse (r : Rows s k i j d f) : Rows s k (rev i) (rev f) (rev d) (rev j) := by
  obtain ⟨_,_,_,_,_,a⟩ := r
  have o := a.land.meter.loc
  exact ⟨_,_,_,_,_,a.land,a.b,a.a,a.z,a.c,a.ab.back o,a.za.back o,a.cz.back o,a.bc.back o,
    a.pb.back,a.pa.back,a.pz.back,a.pc.back,a.ac.back,a.bz.swap.back⟩

theorem Rows.lower (r : Rows s k i j d f) : Rows s k i f d j := by
  simpa only [flipDir] using r.reverse.neg

def ParallelTo (i j : D) := i=j ∨ rev i=j

theorem Rows.pair (r : Rows s k i j d f) : ∃l h a b, Rows s k l h a b ∧ ParallelTo l a := by
  by_cases t : ParallelTo i d
  · exact ⟨_,_,_,_,r,t⟩
  refine ⟨_,_,_,_,r.roll,?_⟩
  obtain ⟨_,_,_,_,_,a⟩ := r
  have u := a.pa.1;have v := a.pb.1;have w := a.pc.1;have x := a.pz.1
  have z (i d j f : D) (l : Turn i j) (b : Turn j d) (e : Turn d f) (k : Turn f i)
      (h : ¬ParallelTo i d) : ParallelTo j f := by
    cases i <;> cases d <;> simp [ParallelTo,rev] at h <;>
      cases j <;> simp [Turn,rev] at l b <;> cases f <;> simp [Turn,rev,ParallelTo] at e k ⊢
  exact z i d j f v w x u t

theorem Rows.east (r : Rows s k i j d f) (u : ParallelTo i d) :
    ∃h a b,Rows s k E h a b ∧ (a=E ∨ a=W) := by
  rcases u with rfl|rfl <;> cases i <;>
    first | exact ⟨_,_,_,r,by decide⟩
          | exact ⟨_,_,_,r.rot,by decide⟩
          | exact ⟨_,_,_,r.rot.rot,by decide⟩
          | exact ⟨_,_,_,r.neg,by decide⟩
          | exact ⟨_,_,_,r.neg.rot,by decide⟩
          | exact ⟨_,_,_,r.neg.rot.rot,by decide⟩
#print axioms Rows.pair
#print axioms Rows.east

end Ring65
