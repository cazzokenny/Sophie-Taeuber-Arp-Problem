import Plus.WeaveGeneral
import Plus.RayLower
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Floor69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

/-- An unsplit cell of a coarsening was already a whole tile. -/
theorem fineOfClear (a : Division h ps) (r : Division h qs) (u : Joins ps qs)
    (m : q∈qs) (f : Clear (gate ps) q) : q∈ps := by
  have k := pinned (r.ok _ m)
  obtain ⟨p,n,t⟩ := a.get (below (r.sub m) k)
  obtain ⟨w,l,d⟩ := u p n
  have e := r.one l m (below d t) k
  subst w
  have o := contain a.localGate (r.ok _ m) f (a.closed n) k t
  have y := Junction.ext (a.ok _ n) (r.ok _ m) (fun _ => ⟨below d,below o⟩)
  exact y ▸ n

/-- At a deep point where every unit interface has been erased, an
incident coarse tile fills the entire star. -/
theorem ownsStar (r : Division h qs) (m : q∈qs) (u : Deep h v)
    (f : ∀d,¬cuts h qs v d) (t : q.has (A v i)) : Deep q v := by
  have l (d : D) : gate qs v d := Classical.byContradiction
    (fun e => f d ⟨allGates u d,e⟩)
  have k (d : D) (x : q.has (A v d)) : q.has (A v (nxt (nxt (rev d)))) :=
    r.closed m _ _ (l d) x
  have w := k _ t
  have y := k _ w
  have z := k _ y
  have a := k _ z
  have b := k _ a
  cases i <;> simp only [A,nxt,rev,Box.has,Deep,V.z] at t w y z a b ⊢ <;> omega

theorem deepUnique (r : Division h qs) (m : q∈qs) (n : p∈qs)
    (u : Deep p v) (t : Deep q v) : q=p :=
  r.one m n (allGates t E).1 (allGates u E).1

/-- A unit segment internal to a split region has an open endpoint.
A spoke ending on the outer boundary may need to be read backwards. -/
theorem splitWitness (a : Division (hex s) ps) (r : Division (hex s) qs)
    (u : Joins ps qs) (m : q∈qs) (f : q∉ps) :
    ∃v d,Deep (hex s) v ∧ cuts (hex s) ps v d ∧ both q v d := by
  apply Classical.byContradiction
  intro no
  apply f
  apply fineOfClear a r u m
  intro v d t
  apply Classical.byContradiction
  intro e
  have y : cuts (hex s) ps v d := ⟨r.cap ⟨q,m,t⟩,e⟩
  rcases (Weave.limits y.1).2.2 with z|z
  · exact no ⟨v,d,z,y,t⟩
  refine no ⟨_,_,z,Weave.cutBack a y,?_⟩
  rw [both,(atOther v d).1,(atOther v d).2]
  exact t.symm

end Floor69
