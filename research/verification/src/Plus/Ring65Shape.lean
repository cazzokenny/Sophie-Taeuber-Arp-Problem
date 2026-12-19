import Plus.Ring65Order
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

theorem noBow (a : Frame s k F v w x y E j E f) : False := by
  have b := a.ab.1;have c := a.bc.1;have d := a.cz.1;have e := a.za.1
  have t := a.pb.1;have u := a.pz.1
  have r := a.bz
  clear a
  cases j <;> cases f <;> simp [Turn,rev,toward,V.z] at b c d e t u <;> try omega
  all_goals
    first | (apply r ⟨v.x,w.z-v.x⟩ <;> simp [toward,V.z] <;> omega)
          | (apply r ⟨w.x,v.z-w.x⟩ <;> simp [toward,V.z] <;> omega)

theorem upOrDown (a : Frame s k F v w x y E j W f) :
    ((j=N ∨ j=L) ∧ (f=S ∨ f=R)) ∨ ((f=N ∨ f=L) ∧ (j=S ∨ j=R)) := by
  have b := a.ab.1;have c := a.bc.1;have d := a.cz.1;have e := a.za.1
  have t := a.pb.1;have u := a.pz.1
  clear a
  cases j <;> cases f <;> simp [Turn,rev,toward,V.z] at b c d e t u ⊢ <;> omega

def Core (s : Int) (k : Nat) := Rows s k E N W S ∨ Rows s k E L W S
theorem upToCore (r : Rows s k E j W f) (h : j=N ∨ j=L) (u : f=S ∨ f=R) : Core s k := by
  rcases h with rfl|rfl <;> rcases u with rfl|rfl
  · exact .inl r
  · exact .inr r.roll.roll.neg
  · exact .inr r
  exact .inl r.roll.neg.rot

theorem Rows.shape (r : Rows s k i j d f) : Core s k := by
  obtain ⟨_,_,_,_,q,h⟩ := r.pair
  obtain ⟨j,a,f,t,rfl|rfl⟩ := q.east h
  · obtain ⟨_,_,_,_,_,t⟩ := t;exact (noBow t).elim
  obtain ⟨_,_,_,_,_,z⟩ := t
  rcases upOrDown z with ⟨l,b⟩|⟨l,b⟩
  · exact upToCore ⟨_,_,_,_,_,z⟩ l b
  exact upToCore (Rows.lower ⟨_,_,_,_,_,z⟩) l b

theorem geometry (u : Narrow04.Index k) (g : Dissection s k ps)
    (b : Division (hex s) qs) (j : Joins ps qs) (l : 2≤qs.length) (h : qs.length≤5) :
    Core s k := by
  obtain ⟨_,_,_,_,r⟩ := coarseRows u g b j l h
  exact r.shape
#print axioms geometry

end Ring65
