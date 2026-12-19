import Plus.Work69Bulk
import Plus.Ring65System
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Ring65
open Floor69 (Bulk Heavy)
namespace Crown69
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

/-- Keep the actual large cell under every normalization of the four-cycle. -/
def Marked (s : Int) (k : Nat) (i j d f : D) :=
  ∃F v w x y,Bulk s F ∧ Frame s k F v w x y i j d f

theorem Marked.rot (r : Marked s k i j d f) : Marked s k (nxt i) (nxt j) (nxt d) (nxt f) := by
  obtain ⟨_,_,_,_,_,tag,a⟩ := r
  exact ⟨_,_,_,_,_,tag.rot,a.land.rot,dspin a.a,dspin a.b,dspin a.c,dspin a.z,a.ab.rot,a.bc.rot,
    a.cz.rot,a.za.rot,a.pa.rot,a.pb.rot,a.pc.rot,a.pz.rot,a.ac.rot,a.bz.rot⟩
theorem Marked.neg (r : Marked s k i j d f) : Marked s k (rev i) (rev j) (rev d) (rev f) := by
  simpa only [next3] using r.rot.rot.rot

theorem Marked.roll (r : Marked s k i j d f) : Marked s k j d f i := by
  obtain ⟨_,_,_,_,_,tag,a⟩ := r
  exact ⟨_,_,_,_,_,tag,a.land,a.b,a.c,a.z,a.a,a.bc,a.cz,a.za,a.ab,a.pb,a.pc,a.pz,a.pa,a.bz,a.ac.swap⟩

theorem Marked.reverse (r : Marked s k i j d f) : Marked s k (rev i) (rev f) (rev d) (rev j) := by
  obtain ⟨_,_,_,_,_,tag,a⟩ := r
  have o := a.land.meter.loc
  exact ⟨_,_,_,_,_,tag,a.land,a.b,a.a,a.z,a.c,a.ab.back o,a.za.back o,a.cz.back o,a.bc.back o,
    a.pb.back,a.pa.back,a.pz.back,a.pc.back,a.ac.back,a.bz.swap.back⟩

theorem Marked.lower (r : Marked s k i j d f) : Marked s k i f d j := by
  simpa only [flipDir] using r.reverse.neg



theorem Marked.pair (r : Marked s k i j d f) : ∃l h a b, Marked s k l h a b ∧ ParallelTo l a := by
  by_cases t : ParallelTo i d
  · exact ⟨_,_,_,_,r,t⟩
  refine ⟨_,_,_,_,r.roll,?_⟩
  obtain ⟨_,_,_,_,_,tag,a⟩ := r
  have u := a.pa.1;have v := a.pb.1;have w := a.pc.1;have x := a.pz.1
  have z (i d j f : D) (l : Turn i j) (b : Turn j d) (e : Turn d f) (k : Turn f i)
      (h : ¬ParallelTo i d) : ParallelTo j f := by
    cases i <;> cases d <;> simp [ParallelTo,rev] at h <;>
      cases j <;> simp [Turn,rev] at l b <;> cases f <;> simp [Turn,rev,ParallelTo] at e k ⊢
  exact z i d j f v w x u t

theorem Marked.east (r : Marked s k i j d f) (u : ParallelTo i d) :
    ∃h a b,Marked s k E h a b ∧ (a=E ∨ a=W) := by
  rcases u with rfl|rfl <;> cases i <;>
    first | exact ⟨_,_,_,r,by decide⟩
          | exact ⟨_,_,_,r.rot,by decide⟩
          | exact ⟨_,_,_,r.rot.rot,by decide⟩
          | exact ⟨_,_,_,r.neg,by decide⟩
          | exact ⟨_,_,_,r.neg.rot,by decide⟩
          | exact ⟨_,_,_,r.neg.rot.rot,by decide⟩

def MarkedCore (s : Int) (k : Nat) := Marked s k E N W S ∨ Marked s k E L W S
theorem upToMarkedCore (r : Marked s k E j W f) (h : j=N ∨ j=L) (u : f=S ∨ f=R) : MarkedCore s k := by
  rcases h with rfl|rfl <;> rcases u with rfl|rfl
  · exact .inl r
  · exact .inr r.roll.roll.neg
  · exact .inr r
  exact .inl r.roll.neg.rot

theorem Marked.shape (r : Marked s k i j d f) : MarkedCore s k := by
  obtain ⟨_,_,_,_,q,h⟩ := r.pair
  obtain ⟨j,a,f,t,rfl|rfl⟩ := q.east h
  · obtain ⟨_,_,_,_,_,_,t⟩ := t;exact (noBow t).elim
  obtain ⟨_,_,_,_,_,tag,z⟩ := t
  rcases upOrDown z with ⟨l,b⟩|⟨l,b⟩
  · exact upToMarkedCore ⟨_,_,_,_,_,tag,z⟩ l b
  exact upToMarkedCore (Marked.lower ⟨_,_,_,_,_,tag,z⟩) l b

end Crown69
