import Plus.StepNarrowGates
open Poly hiding L R
open HalfNet HalfNet.D Net45 Junction
namespace Narrow04
set_option maxHeartbeats 4000000
variable {p q : Box} {v w u : V} {d : D} {s a b e : Int} {k : Nat}
variable {ps qs : List Box} {F : Gates} {x y z : V} {i j : D} {c : Graph} {cs : List Graph}

/-- Counts for which the two junctions and triangular unions are excluded. -/
def Range (k : Nat) := k=10 ∨ IsPrime k ∧ 11≤k

theorem proper (b : Division (hex s) qs) (l : 2≤qs.length) (m : q∈qs) : q≠hex s := by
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

theorem nonsquare (r : Range k) (g : Meter s k (gate ps)) (b : Division (hex s) ps)
    (l : 2≤ps.length) (p : Box) (m : p∈ps) (t : Int) : p.area≠t^2 := by
  obtain ⟨n,v,w,y⟩ := g.read _ (b.ok p m) (proper b l m) (b.sub m) (b.closed m)
  intro e
  unfold weight at y
  rw [e] at y
  rcases r with rfl|⟨hp,h⟩
  · exact Ten04.noSquareMass g.pos v w y
  by_cases z : 0<t
  · exact Arm05.noTriangleMass hp h z g.pos v w y
  by_cases j : t=0
  · subst t
    have := Int.mul_pos (show (0:Int)<n by omega) (Int.mul_pos g.pos g.pos)
    grind
  exact Arm05.noTriangleMass (t:=-t) hp h (by omega) g.pos v w (by grind)

theorem makeMesh (r : Range k) (g : Meter s k (gate ps)) (b : Division (hex s) ps)
    (l : 2≤ps.length) (f : ps.length≤4) : Mesh s true ps := by
  refine ⟨f,g.pos,b.ok,fun _ m => b.sub m,?_,fun _ m => b.get m,
    fun _ => nonsquare r g b l⟩
  intro p x q y n
  have := Few.separate (b.ok _ x) (b.ok _ y) (fun _ a t => n (b.one x y a t))
  unfold Few.Before at this;unfold split;omega

theorem startRay (b : Mesh s true ps) (a : Division (hex s) ps) (l : 2≤ps.length) :
    ∃v d, deep s true v ∧ ray ps v d := by
  have o : deep s true HalfNet.origin := by have := b.pos;simp only [deep,HalfNet.origin,V.z];omega
  by_cases y : ∃d,ray ps HalfNet.origin d
  · obtain ⟨d,m⟩ := y;exact ⟨_,_,o,m⟩
  obtain ⟨p,u,w⟩ := b.cover _ (inWinBoth o E).1
  exact innerEdge b u (aroundOrigin b u w (fun d t => y ⟨d,t⟩)) (proper a l u)

theorem crossed (b : Mesh s true ps) (z : Division (hex s) ps) (l : 2≤ps.length)
    (c : ¬ HasChord s (gate ps)) (h : NoFullY s (gate ps)) :
    ∃v w d, HalfNet.Cross s true ps v w d := by
  have first : ∃v,junction s true ps v := by
    obtain ⟨v,d,a,r⟩ := startRay b z l
    rcases extend b a r with e|⟨w,_,t⟩
    · by_cases x : ray ps v (rev d)
      · rcases extend b a x with g|⟨w,_,t⟩
        · exact (c ⟨_,a,d,toBeam e,toBeam g⟩).elim
        exact ⟨w,t⟩
      obtain ⟨p,m,y⟩ := notRay x
      exact ⟨v,a,entry b a m y (by rwa [show rev (rev d)=d by cases d <;> rfl])⟩
    exact ⟨w,t⟩
  obtain ⟨v,f⟩ := first
  have n := noStarAt c h f.1
  obtain ⟨d,w,r,g,_⟩ := obstruction b f n
  have m := noStarAt c h g.1
  exact ⟨v,w,d,f.1,g.1,r,char b f g r n m,char b g f (backward r) m n,
    beam b f.2 g.2 r⟩

theorem fourImpossible (r : Range k) (z : Division (hex s) ps) (g : Meter s k (gate ps))
    (c : ¬HasChord s (gate ps)) (h : NoFullY s (gate ps)) (l : 2≤ps.length)
    (f : ps.length≤4) : False := by
  obtain ⟨v,w,d,a,b,y,i,j,u⟩ := crossed (makeMesh r g z l f) z l c h
  rcases r with rfl|⟨hp,m⟩
  · exact twinTen d g a b (toWall y u) (toArms i) (toArms j)
  exact blockTwin hp m d g a b (toWall y u) (toArms i) (toArms j)

end Narrow04
