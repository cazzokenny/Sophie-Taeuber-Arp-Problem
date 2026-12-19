import Plus.Work69Glide
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Dual69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Weave
variable {e r : Net45.Edge} {p' q' : Box}

def Neighbors (p q : Box) := p≠q ∧ ∃v d,Flanks p q v d

theorem Neighbors.symm (h : Neighbors p q) : Neighbors q p := by
  obtain ⟨h,v,d,f⟩ := h
  exact ⟨Ne.symm h,_,_,f.flip⟩

theorem label (a : Atlas (hex s) ps [c]) (m : e∈c.edges) :
    ∃p∈ps,∃q∈ps,p≠q ∧ Labeled p q e :=
  twoSides a.toDivision (maximal a m).2.1.1.start

theorem read (a : Atlas (hex s) ps [c]) (t : e∈c.edges)
    (m : p∈ps) (n : q∈ps) (f : Labeled p q e) (u : e.onRay v d) (h : Up d) :
    Flanks p q v d := by
  have r := maximal a t
  have eq := (r.forward a.toDivision u h).1
  subst d
  rcases u with (⟨rfl,_⟩|⟨_,l⟩)|l
  · exact f
  · exact (anti _ l).elim
  exact travelPair a.toDivision m n r.2.1.1 f (.inr l.1.1) l.1.2

theorem lift (a : Atlas (hex s) ps [c]) (m : p∈ps) (n : q∈ps)
    (u : p≠q) (f : Flanks p q v d) (z : Up d) :
    ∃e∈c.edges,Labeled p q e ∧ e.onRay v d := by
  obtain ⟨e,t,h⟩ := ray a (f.cut a.toDivision m n u)
  obtain ⟨p',i,q',j,_,l⟩ := label a t
  have x := read a t i j l h z
  have e1 := a.toDivision.one m i f.1 x.1
  have e2 := a.toDivision.one n j f.2 x.2
  subst p';subst q'
  exact ⟨_,t,l,h⟩

def JoinsPair (p q : Box) (e : Net45.Edge) := Labeled p q e ∨ Labeled q p e

theorem paired (a : Atlas (hex s) ps [c]) (h : e∈c.edges)
    (m : p∈ps) (_n : q∈ps) (t : Labeled p q e) : p≠q := by
  rintro rfl
  exact (maximal a h).2.1.1.start.2 ⟨_,m,t⟩

theorem oneSegment (a : Atlas (hex s) ps [c]) (m : p∈ps) (n : q∈ps)
    (h : e∈c.edges) (b : r∈c.edges)
    (u : JoinsPair p q e) (t : JoinsPair p q r) : e=r := by
  rcases u with x|x <;> rcases t with y|y
  · exact uniqueEdge a m n (paired a h m n x) h b x y
  · exact (asymmetric a m n (paired a h m n x) h b x y).elim
  · exact (asymmetric a n m (paired a h n m x) h b x y).elim
  exact uniqueEdge a n m (paired a h n m x) h b x y

theorem touching (a : Atlas (hex s) ps [c]) (m : p∈ps) (n : q∈ps) :
    Neighbors p q ↔ ∃e∈c.edges,JoinsPair p q e := by
  constructor
  · rintro ⟨t,v,d,f⟩
    by_cases b : Up d
    · obtain ⟨e,h,l,_⟩ := lift a m n t f b
      exact ⟨e,h,.inl l⟩
    obtain ⟨e,h,l,_⟩ := lift a n m (Ne.symm t) f.flip ((upRev d).mpr b)
    exact ⟨e,h,.inr l⟩
  rintro ⟨e,h,t|t⟩
  · exact ⟨paired a h m n t,_,_,t⟩
  exact Neighbors.symm ⟨paired a h n m t,_,_,t⟩

#print axioms oneSegment
#print axioms touching

end Dual69
