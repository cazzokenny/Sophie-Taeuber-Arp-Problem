import Plus.NetLimits
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}

variable {s a b e f : Int} {k : Nat} {ps : List Box} {F : Gates} {x y z : V} {i j : D}

variable {qs : List Box} {cs : List Graph}
open Poly.Edge
theorem inputGrid (u : EqualGrid s k ps) : Division (hex s) ps ∧ Paid s k ps := by
  have := u.side
  refine ⟨⟨by simp only [hex,Box.ok];omega,u.ok,u.cover⟩,?_⟩
  intro q m;exact ⟨1,by decide,by simpa [Junction.weight] using u.areas _ m⟩

theorem joinsGate (u : Joins ps qs) (e : gate ps v d) : gate qs v d := by
  obtain ⟨q,m,t,b⟩ := e;obtain ⟨r,n,k⟩ := u _ m
  exact ⟨_,n,below k t,below k b⟩
theorem inheritsY (u : Joins ps qs) (h : NoFullY s (gate ps)) :
    NoFullY s (gate qs) := by
  have r (v : V) (d : D) (k : Beam (gate qs) v d) : Beam (gate ps) v d :=
    fun x m e => k x m (joinsGate u e)
  exact fun v m d b t => h _ m _ (r v d b) ⟨r _ _ t.1,r _ _ t.2⟩
theorem joinsPaid (u : EqualGrid s k ps) (b : Division (hex s) qs) (j : Joins ps qs)
    (l : 2≤qs.length) : Paid s k qs := by
  have t := measuring (inputGrid u).1 u.side (inputGrid u).2
  intro q m
  have r : q≠hex s := by
    intro e;subst q
    have z : ∀v∈qs,v=hex s := fun v n =>
      b.one n m (pinned (b.ok _ n)) (below (b.sub n) (pinned (b.ok _ n)))
    have a := List.perm_cons_erase m
    have f := (List.nodup_cons.mp (a.nodup_iff.mp b.nodup)).1
    have h := a.length_eq
    have c : qs.erase (hex s)≠[] := by intro k;rw [k] at h;simp at h;omega
    obtain ⟨v,o,y⟩ := List.exists_cons_of_ne_nil c
    have i : v∈qs.erase (hex s) := by simp [y]
    have := z v (a.mem_iff.mpr (List.mem_cons_of_mem _ i));subst v;exact f i
  obtain ⟨i,f,_,w⟩ := t.read _ (b.ok _ m) r (b.sub m)
    (fun _ _ h => b.closed m _ _ (joinsGate j h))
  exact ⟨i,f,w⟩

def ContainsY (s : Int) (ps : List Box) :=
  ∃v,Deep (hex s) v ∧ ∃i,Beam (gate ps) v i ∧ Arms (gate ps) v i

theorem gridReduction (hp : IsPrime k) (o : 11≤k) (u : EqualGrid s k ps)
    (b : Division (hex s) qs) (j : Joins ps qs) (a : Drawing s qs cs)
    (l : 2≤qs.length) (f : qs.length≤5) :
    ContainsY s ps ∨ (qs.length=5 ∧ ∃c,cs=[c] ∧ Cycle4 c) := by
  by_cases h : ContainsY s ps
  · exact .inl h
  have n : NoFullY s (gate ps) := fun _ m _ t e => h ⟨_,m,_,t,e⟩
  exact .inr (onlyCycle hp o u.side b a (joinsPaid u b j l) (inheritsY j n) l f)

theorem p11 : IsPrime 11 := by
  refine ⟨by decide,?_⟩
  intro a l h
  have : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
theorem p13 : IsPrime 13 := by
  refine ⟨by decide,?_⟩
  intro a l h
  have : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
theorem p17 : IsPrime 17 := by
  refine ⟨by decide,?_⟩
  intro a l h
  have : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 ∨ a=15 ∨ a=16 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem smallPrimeCases (p : k=11 ∨ k=13 ∨ k=17) (u : EqualGrid s k ps)
    (b : Division (hex s) qs) (j : Joins ps qs) (a : Drawing s qs cs)
    (l : 2≤qs.length) (f : qs.length≤5) :
    ContainsY s ps ∨ (qs.length=5 ∧ ∃c,cs=[c] ∧ Cycle4 c) := by
  apply gridReduction _ (by omega) u b j a l f
  rcases p with rfl|rfl|rfl
  · exact p11
  · exact p13
  exact p17

end Net45
