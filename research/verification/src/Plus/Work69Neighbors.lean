import Plus.Work69Label
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Dual69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Weave
variable {e r : Net45.Edge} {p' q' : Box}

noncomputable def degree (ps : List Box) (p : Box) :=
  tot ps (fun q => tag (Neighbors p q))

theorem directed (a : Atlas (hex s) ps [c]) (m : p∈ps) (n : q∈ps) :
    tag (Neighbors p q) =
      tot c.edges (fun e => tag (Labeled p q e)+tag (Labeled q p e)) := by
  rw [changeTot (fun e t => (tagOr (P:=Labeled p q e) (Q:=Labeled q p e)
    (fun x y => asymmetric a m n (paired a t m n x) t t x y)).symm)]
  change _ = tot c.edges (fun e => tag (JoinsPair p q e))
  rw [once (a.placed _ List.mem_cons_self).ne _ (fun _ t _ b => oneSegment a m n t b)]
  exact congrArg tag (propext (touching a m n))

theorem countLabels (a : Atlas (hex s) ps [c]) (t : e∈c.edges) :
    tot ps (fun p => tot ps (fun q => tag (Labeled p q e)))=1 := by
  obtain ⟨p,m,q,n,_,l⟩ := label a t
  have h (x : Box) (i : x∈ps) (y : Box) (j : y∈ps) :
      Labeled x y e ↔ p=x ∧ q=y := by
    refine ⟨fun b => ⟨a.toDivision.one m i l.1 b.1,a.toDivision.one n j l.2 b.2⟩,?_⟩
    rintro ⟨rfl,rfl⟩;exact l
  have r (x : Box) (i : x∈ps) :
      tot ps (fun y => tag (Labeled x y e))=tag (p=x) := by
    rw [changeTot (fun y j => congrArg tag (propext (h x i y j)))]
    by_cases b : p=x
    · simp only [b,true_and];rw [Net45.delta a.toDivision.nodup,yes n,yes trivial]
    simp only [b,false_and,no (not_false),zeroTot]
  rw [changeTot r,Net45.delta a.toDivision.nodup,yes m]

theorem handshake (a : Atlas (hex s) ps [c]) :
    tot ps (degree ps)=2*c.edges.length := by
  unfold degree
  rw [changeTot (fun p m => changeTot (fun q n => directed a m n))]
  have h (p : Box) :
      tot ps (fun q => tot c.edges (fun e => tag (Labeled p q e)+tag (Labeled q p e))) =
      tot c.edges (fun e => tot ps (fun q => tag (Labeled p q e)+tag (Labeled q p e))) := swapTot _ _ _
  rw [changeTot (fun p _ => h p),swapTot]
  have r (e : Net45.Edge) (m : e∈c.edges) :
      tot ps (fun p => tot ps (fun q => tag (Labeled p q e)+tag (Labeled q p e)))=1+1 := by
    rw [changeTot (fun _ _ => addTot _ _ _),addTot,countLabels a m,swapTot,countLabels a m]
  rw [changeTot r,addTot,oneTot];omega

#print axioms handshake

end Dual69
