import Plus.SmallWeight
open Poly Junction Peel
namespace Few
set_option maxHeartbeats 1600000
variable {s w : Int} {k i : Nat} {r u : Box} {ps qs : List Box}

theorem symmetric {p q : Box} (h : Cong p q) (g : Central p) : Central q := by
  suffices Central p ↔ Central q from this.mp g
  clear g
  induction h with
  | refl => rfl
  | move => simp only [Central,move];omega
  | turn => simp only [Central,turn];omega
  | mirror => simp only [Central,mirror];omega
  | trans _ _ a b => exact a.trans b
  | symm _ h => exact h.symm

theorem Part.noTwo (p : Part s k r ps) (h : Central r) (pos : 0<s) (l : 0<k) :
    ps.length≠2 := by
  intro z
  have E := p.areas
  have O := p.ok
  have U := p.unique
  have C := p.cover
  cases ps with
  | nil => simp at z
  | cons a y =>
    cases y with
    | nil => simp at z
    | cons b xs =>
      have e : xs=[] := by simpa using z
      subst xs
      have A := E a (by simp)
      have B := E b (by simp)
      unfold weight at A B
      have g := Int.mul_pos pos pos
      have d : 0<a.area := Int.lt_of_mul_lt_mul_left (a:=k) (by grind) (by omega)
      have f : a.area=b.area := Int.eq_of_mul_eq_mul_left (show (k:Int)≠0 by omega) (by grind)
      have y := bisect h (O a (by simp)) (O b (by simp)) C d f
      exact (List.pairwise_cons.mp U).1 b (by simp) y

def Apart (ps qs : List Box) := ∀ p∈ps,∀ q∈qs,¬ Cong p q
theorem Part.armLength (p : Part s k r ps) (pos : 0<s) (eq : k*w=3*i*s)
    (h : Cong (tile w s 0) r) : ps.length=i := by
  have f := p.weightOf
  unfold weight at f
  rw [←h.sameArea] at f
  simp only [tile,Box.area] at f
  have e := congrArg (fun z : Int => z*s) eq;dsimp only at e
  have v := Int.mul_pos pos pos
  have t : (ps.length:Int)=i := Int.eq_of_mul_eq_mul_left (show 6*s^2≠0 by grind) (by grind)
  omega

theorem twoArms (p : Part s k r ps) (q : Part s k u qs) (x : Apart ps qs)
    (pos : 0<s) (l : 0<k) (small : k≤9) (a : 1≤i) (b : 3*i≤k) (eq : k*w=3*i*s)
    (h : Cong (tile w s 0) r) (g : Cong (tile w s 0) u) :
    k=9 ∧ w=s ∧ ps.length=3 ∧ qs.length=3 := by
  have t := p.armLength pos eq h
  have y := q.armLength pos eq g
  have z : Central (tile w s 0) := by simp only [Central,tile];omega
  have j := p.noTwo (symmetric h z) pos l
  by_cases d : i=1
  · have e := p.single (by omega)
    have f := q.single (by omega)
    exact False.elim (x r (by rw [e];simp) u (by rw [f];simp) (h.symm.trans g))
  rw [show k=9 by omega,show i=3 by omega] at eq
  norm_cast at eq;omega

theorem fullYLimit {p q r : Box} {a b c : List Box} {x y : Int}
    (P : Part s k p a) (Q : Part s k q b) (R : Part s k r c)
    (ab : Apart a b) (bc : Apart b c) (ca : Apart c a)
    (pos : 0<s) (l : 0<k) (small : k≤9)
    (h : inside s x y) (e : sectors s x y p q r ∨ inverted s x y p q r) :
    k=9 ∧ matching (tile s s 0) p q r := by
  obtain ⟨i,w,A,B,_,F,G⟩ := Few.arbitraryY small l h ⟨P.eq,Q.eq,R.eq⟩ e
  rcases G with g|g|g
  · obtain ⟨z,t,_⟩ := twoArms P Q ab pos l small A B F g.1 g.2
    exact ⟨z,.inl (t ▸ g)⟩
  · obtain ⟨z,t,_⟩ := twoArms Q R bc pos l small A B F g.1 g.2
    exact ⟨z,.inr (.inl (t ▸ g))⟩
  obtain ⟨z,t,_⟩ := twoArms R P ca pos l small A B F g.1 g.2
  exact ⟨z,.inr (.inr (t ▸ g))⟩
#print axioms fullYLimit
end Few
