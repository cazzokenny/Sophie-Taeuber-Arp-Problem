import Plus.Work69Choice
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Dual69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Weave
variable {e r : Net45.Edge} {p' q' : Box}

variable {f : V → Box}

theorem Adj.flip (t : Adj c f p q) : Adj c f q p := by
  rcases t with n|n|n
  · exact .inl n.symm
  · exact .inr (.inr n)
  exact .inr (.inl n)

theorem Adj.distinct (t : Adj c f p q) : p≠q := by
  rcases t with n|⟨_,_,_,n⟩|⟨_,_,_,n⟩
  · exact n.1
  · exact n.1
  exact Ne.symm n.1

noncomputable def augDegree (ps : List Box) (c : Graph) (f : V → Box) (p : Box) :=
  tot ps (fun q => tag (Adj c f p q))

theorem augGe (ps : List Box) (c : Graph) (f : V → Box) (p : Box) :
    degree ps p≤augDegree ps c f p := by
  apply minTot
  intro q n
  have x : Neighbors p q → Adj c f p q := Or.inl
  unfold tag;split <;> split <;> grind

theorem edgeSplit (a : Atlas (hex s) ps [c]) (m : p∈ps) (n : q∈ps) :
    tag (Adj c f p q)=tag (Neighbors p q)+(tag (Added c f p q)+tag (Added c f q p)) := by
  have t : Neighbors p q → (Added c f p q ∨ Added c f q p) → False := by
    rintro k (⟨_,_,l⟩|⟨_,_,l⟩)
    · exact unused a.toDivision m n l.2 k
    exact unused a.toDivision n m l.2 k.symm
  rw [Adj,tagOr t,tagOr (different a m n)]

theorem augCount (g : Dissection s k ps) (a : Atlas (hex s) ps [c]) (b : Fans ps c f) :
    tot ps (augDegree ps c f)=2*(3*k-c.r-3) := by
  have h (p : Box) (m : p∈ps) :
      augDegree ps c f p=degree ps p+
        (tot ps (fun q => tag (Added c f p q))+tot ps (fun q => tag (Added c f q p))) := by
    rw [augDegree,changeTot (fun _ n => edgeSplit (f:=f) a m n),addTot,addTot,degree]
  rw [changeTot h,addTot,addTot,handshake a,orientedCount a b,swapTot,orientedCount a b]
  have := (budgets g a).2.1
  omega

#print axioms augCount

end Dual69
