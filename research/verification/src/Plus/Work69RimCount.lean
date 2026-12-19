import Plus.Work69RimLabel
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Dual69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Weave
variable {e r : Net45.Edge} {p' q' : Box}

theorem oneTile (a : Atlas (hex s) ps [c]) (b : e∈c.edges)
    (m : p∈ps) (n : q∈ps) (u : Marks s p e) (t : Marks s q e) : p=q := by
  obtain ⟨v,d,h,l⟩ := u
  obtain ⟨w,i,y,r⟩ := t
  have eq : v=w ∧ d=i := by
    have := (a.placed _ List.mem_cons_self).anchor _ b
    have := boundaryRay a b h l.1
    have := boundaryRay a b y r.1
    grind
  obtain ⟨rfl,rfl⟩ := eq
  exact a.toDivision.one m n l.2.2.1 r.2.2.1

theorem named (a : Atlas (hex s) ps [c]) (b : e∈c.edges) :
    (∃p∈ps, Marks s p e) ↔ ¬c.inner e := by
  have g := a.placed _ List.mem_cons_self
  have select (v : V) (d : D) (f : e.onRay v d) (h : ¬Deep (hex s) v) :
      ∃p∈ps, Marks s p e := by
    have z := a.part List.mem_cons_self (show c.wall v d from ⟨_,b,f⟩)
    obtain ⟨p,m,t⟩ := a.toDivision.get z.1.1
    exact ⟨_,m,v,d,f,h,z.1,t,fun k => z.2 ⟨_,m,t,k⟩⟩
  constructor
  · rintro ⟨_,_,v,d,f,l⟩
    rcases boundaryRay a b f l.1 with u|u
    · exact fun x => u.2.2 x.1
    exact fun x => u.2.2 x.2
  intro h
  by_cases i : e.a∈c.nodes
  · exact select e.b (rev e.dir) (.inl (.inr ⟨rfl,rfl⟩)) (fun d => h ⟨i,(g.ends _ b).2.mp d⟩)
  exact select e.a e.dir (.inl (.inl ⟨rfl,rfl⟩)) (fun d => i ((g.ends _ b).1.mp d))

noncomputable def outerCount (s : Int) (ps : List Box) :=
  tot ps (fun p => tag (Outer s p))

/-- Boundary tiles are counted by the outgoing spokes. When two
spokes share a boundary vertex the intervening tile is still counted. -/
theorem outer (a : Atlas (hex s) ps [c]) (u : Floor69.Joined s ps) :
    outerCount s ps=c.r := by
  have row (p : Box) (m : p∈ps) :
      tag (Outer s p)=tot c.edges (fun e => tag (Marks s p e)) := by
    rw [once (a.placed _ List.mem_cons_self).ne _ (fun _ i _ j => oneMark a u m i j)]
    exact congrArg tag (propext (anchorExists a m))
  rw [outerCount,changeTot row,swapTot]
  apply changeTot
  intro e i
  rw [once a.toDivision.nodup _ (fun _ m _ n => oneTile a i m n)]
  exact congrArg tag (propext (named a i))

#print axioms outer

end Dual69
