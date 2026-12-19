import Plus.BorderMate
import Plus.SplitPrime
open Poly Poly.Edge Rail20
open Cut20
namespace Border19
set_option maxHeartbeats 3300000
set_option linter.unusedSectionVars false
variable {p m : Nat} {s k t a b x y u v r z i j n w : Int} {ps ds : List Box} {q C D : Box} {c : Cell}
variable {up : Bool}


theorem matePerm (r : ps.Perm ds) (h : Mate20.Conclusion p m s ps) :
    Mate20.Conclusion p m s ds := by
  refine ⟨?_,fun q n => h.2 q (r.mem_iff.mpr n)⟩
  intro f q n v
  obtain ⟨e,d,u,i,j,g⟩ := h.1 f q (r.mem_iff.mpr n) v
  apply Classical.byContradiction
  intro z
  let A := Mate20.copyOf p m s f
  let R := fun a b => A a → A b → ¬Cong a b
  have l : ds.Pairwise R := List.pairwise_iff_forall_sublist.mpr
    (fun {a b} y va vb c => z ⟨a,b,y,va,vb,c⟩)
  have w : ps.Pairwise R := (List.Perm.pairwise_iff (R:=R)
    (fun v a b e => v b a e.symm) r).mpr l
  exact w.forall_sublist u i j g

/-- A fixed pentagon and exactly one other exceptional tile.
The cap may appear anywhere in the original list. -/
theorem copies (hp : IsPrime p) (hq : IsPrime (p+2)) (lp : 11≤p)
    (g : EqualGrid s p ds) (r : ds.Perm (tiles s k t ps))
    (u : (p:Int)*(s-k)=3*(p/3:Nat)*s) (e : exceptions ps=[D]) :
    Mate20.Conclusion p (p/3) s ds := by
  obtain ⟨_,b,_⟩ := Split20.size hp hq lp
  have a : Fixed p (p/3) s k t ps := ⟨gridPerm g r,by omega,.inr b,u⟩
  exact matePerm r.symm (repeated (singleSign a e).1 hp hq lp b e)

/-- The two existence statements in §10, in the integer lattice
obtained by clearing the common rational denominator. -/
def SignedPerfect (p m : Nat) :=
  ∃ s k t ps,Dissection s p (tiles s k t ps) ∧ Setup p m s k t ps

def PairPerfect (p m : Nat) :=
  ∃ s k t ps D,Dissection s p (tiles s k t ps) ∧ Fixed p m s k t ps ∧ exceptions ps=[D]

theorem toSigned (a : PairPerfect p m) : SignedPerfect p m := by
  obtain ⟨s,k,t,ps,D,g,h,v⟩ := a
  exact ⟨s,k,t,ps,g,(singleSign h v).1⟩

theorem toSquares (l : 3≤m) (a : SignedPerfect p m) : Join20.Squares m := by
  obtain ⟨s,k,t,ps,g,v⟩ := a
  have j := assemble v l
  exact ⟨_,_,Join20.square j true,Join20.square j false,Join20.distinct j g.separate⟩

theorem copiesP (g : EqualGrid s 119989756886297 ds) (r : ds.Perm (tiles s k t ps))
    (u : 119989756886297*(s-k)=3*39996585628765*s) (e : exceptions ps=[D]) :
    Mate20.Conclusion 119989756886297 39996585628765 s ds :=
  copies Split20.studyPrimes.1 Split20.studyPrimes.2.1 (by decide) g r (by
    rw [show 119989756886297/3=39996585628765 by decide];exact u) e

end Border19
