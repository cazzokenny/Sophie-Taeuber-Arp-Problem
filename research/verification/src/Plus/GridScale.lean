import Plus.Four
open Poly
namespace Screen
set_option maxHeartbeats 2200000

theorem enlarge {p q : Box} (k : Int) (h : Cong p q) :
    Cong (stretch k p) (stretch k q) := by
  induction h with
  | refl => exact .refl _
  | move p x y =>
    have a : stretch k (move p x y)=move (stretch k p) (x*k) (y*k) := by
      simp only [stretch,move,Int.add_mul]
    rw [a];exact .move _ _ _
  | turn p =>
    have a : stretch k (turn p)=turn (stretch k p) := by simp only [stretch,turn,Int.neg_mul]
    rw [a];exact .turn _
  | mirror => exact .mirror _
  | trans _ _ u v => exact .trans u v
  | symm _ u => exact .symm u

def frame (f : Box → Box) := ∃ k, k<12 ∧ ∀ p, f p=oriented p k

theorem rotate {f : Box → Box} (u : frame f) : frame (fun p => turn (f p)) := by
  obtain ⟨k,l,t⟩ := u
  refine ⟨(if k<6 then 0 else 6)+(k+1)%6,by split <;> omega,?_⟩
  intro p;dsimp only;rw [t]
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 by omega)
    with z|z|z|z|z|z|z|z|z|z|z|z <;> rw [z] <;> simp [oriented,turns,turn,mirror]

theorem reflect {f : Box → Box} (u : frame f) : frame (fun p => mirror (f p)) := by
  obtain ⟨k,l,t⟩ := u
  refine ⟨(if k<6 then 6 else 0)+(12-k)%6,by split <;> omega,?_⟩
  intro p;dsimp only;rw [t]
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 by omega)
    with z|z|z|z|z|z|z|z|z|z|z|z <;> rw [z] <;> simp [oriented,turns,turn,mirror]

theorem composition {xs ys zs : List Box} (a : SameLayout xs ys) (b : SameLayout ys zs) :
    SameLayout xs zs := by
  obtain ⟨i,t,h⟩ := a
  obtain ⟨j,_,g⟩ := b
  have f : frame (fun p => oriented p i) := ⟨i,t,fun _ => rfl⟩
  have r (n : Nat) : frame (fun p => turns (if j<6 then oriented p i else mirror (oriented p i)) n) := by
    induction n with
    | zero => simp only [turns];by_cases z : j<6
              · simp only [z,if_true];exact f
              simp only [z,if_false];exact reflect f
    | succ n ih => exact rotate ih
  obtain ⟨k,l,y⟩ := r (j%6)
  have w : (fun p => oriented (oriented p i) j) = (fun p => oriented p k) := funext y
  have d := (h.map (fun p => oriented p j)).trans g
  rw [List.map_map] at d
  refine ⟨k,l,?_⟩
  have e : (fun p => oriented p j) ∘ (fun p => oriented p i) = (fun p => oriented p k) := w
  rw [e] at d;exact d

/-- The final table is meaningful at every lattice multiplier. This
implication isolates the remaining burden of the geometric search. -/
theorem fixed {s k : Int} {xs : List Box} {c : Candidate} (h : Dissection s 9 xs)
    (b : s≤504) (a : 0<k) (hs : s=c.side*k) (m : c∈candidates)
    (l : SameLayout xs ((cl c).map (stretch k))) :
    s=504 ∧ k=1 ∧ ∃ t∈layouts, SameLayout xs t := by
  have g : ((cl c).map (stretch k)).Pairwise (fun p q => ¬Cong p q) := by
    obtain ⟨j,_,u⟩ := l
    apply u.pairwise _ (fun w d => w d.symm)
    rw [List.pairwise_map]
    exact h.separate.imp (fun {p q} w d => w ((orientation p j).trans (d.trans (orientation q j).symm)))
  rw [List.pairwise_map] at g
  obtain ⟨v,t,r,w⟩ := table_classification c m (g.imp (fun d e => d (enlarge k e)))
  rw [v] at hs
  have f : k=1 := by omega
  rw [f] at l
  have o : stretch 1 = id := by funext p;simp [stretch]
  rw [o,List.map_id] at l
  exact ⟨by omega,f,t,r,composition l w⟩
#print axioms fixed
end Screen
