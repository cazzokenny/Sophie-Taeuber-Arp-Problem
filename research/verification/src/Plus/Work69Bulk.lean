import Plus.Work69Weight
import Plus.Work69Monotone
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Floor69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

variable {F : Gates}

theorem Bulk.rot (f : Bulk s F) : Bulk s (Net45.rotate F) := by
  obtain ⟨p,h,y,z,w⟩ := f
  refine ⟨turn p,turnOk h,?_,spinClear z,?_⟩
  · simpa [turn,hex] using spinUnder y
  rw [←(Cong.turn p).sameArea];exact w

theorem Bulk.neg (f : Bulk s F) : Bulk s (negF F) := f.rot.rot.rot

theorem Bulk.reflect (f : Bulk s F) : Bulk s (rf F) := by
  obtain ⟨p,h,y,z,w⟩ := f
  refine ⟨Trident.backwards p,?_,?_,?_,?_⟩
  · simp only [Trident.backwards,Box.ok] at h ⊢;omega
  · simp only [Trident.backwards,Under,hex] at y ⊢;omega
  · intro v d m
    exact z _ _ ⟨(reflectCells p v d).2.mp m.2,(reflectCells p v d).1.mp m.1⟩
  simp only [Trident.backwards,Box.area] at w ⊢;grind

def Heavy (s : Int) (qs : List Box) := ∃q∈qs,30*s^2≤9*q.area

/-- Any complete cover by closed regions puts the marked tile wholly in
one of them. Merely knowing the total area would lose this information. -/
theorem heavy (f : Bulk s F) (h : Local F) (r : Covers (hex s) qs)
    (o : ∀q∈qs,q.ok) (j : ∀q∈qs,Shut F q) : Heavy s qs := by
  obtain ⟨p,l,b,t,e⟩ := f
  have i := pinned l
  obtain ⟨q,m,v⟩ := draw (ps:=qs) (t:=pin p) (by rw [r,Box.ind,if_pos (below b i)];decide)
  have y := monoArea l (o _ m) (contain h l t (j q m) i v)
  exact ⟨_,m,by omega⟩

theorem closedBy (g : Meter s k F) (T : Cell → Prop)
    (r : ∀t,q.has t ↔ (hex s).has t ∧ T t)
    (h : ∀v,F v E → (T (A v E) ↔ T (B v E)))
    (i : ∀v,F v N → (T (A v N) ↔ T (B v N)))
    (l : ∀v,F v R → (T (A v R) ↔ T (B v R))) : Shut F q := by
  have m (d : D) (j : ∀v,F v d → (T (A v d) ↔ T (B v d))) (v : V) (t : F v d) :
      q.has (A v d) ↔ q.has (B v d) := by
    rw [r,r];simp only [(g.cap _ _ t).1,(g.cap _ _ t).2,true_and];exact j _ t
  intro v d t
  cases d with
  | E => exact (m _ h v t).mp
  | N => exact (m _ i v t).mp
  | R => exact (m _ l v t).mp
  | W => exact backwardsShut g.loc (m _ h) t
  | S => exact backwardsShut g.loc (m _ i) t
  | L => exact backwardsShut g.loc (m _ l) t

end Floor69
