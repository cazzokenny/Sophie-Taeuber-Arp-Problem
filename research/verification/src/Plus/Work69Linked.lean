import Plus.Work69Augment
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Dual69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Weave
variable {e r : Net45.Edge} {p' q' : Box}

def Linked (ps : List Box) (R : Box → Box → Prop) :=
  ∀F : Box → Prop, (∀p∈ps,∀q∈ps,R p q → (F p ↔ F q)) →
    ∀p∈ps,∀q∈ps,F p ↔ F q

/-- Transfer any invariant of side contacts through unit triangles.
This works for arbitrary divisions of a strip box. -/
theorem connected (g : Division h ps) : Linked ps Neighbors := by
  intro F t
  let U (x : Cell) := ∃p∈ps,p.has x ∧ F p
  have val (p : Box) (m : p∈ps) (x : Cell) (b : p.has x) : U x ↔ F p := by
    constructor
    · rintro ⟨q,n,k,y⟩
      rwa [g.one m n b k]
    exact fun u => ⟨_,m,b,u⟩
  have a : Net45.Stable h U := by
    intro v d w
    obtain ⟨p,m,l⟩ := g.get w.1
    obtain ⟨q,n,r⟩ := g.get w.2
    rw [val _ m _ l,val _ n _ r]
    by_cases e : p=q
    · rw [e]
    exact t p m q n ⟨e,v,d,l,r⟩
  have f (p : Box) (m : p∈ps) : F p ↔ U (pin h) := by
    have y := pinned (g.ok p m)
    exact (val _ m _ y).symm.trans (descends g.valid a (below (g.sub m) y))
  exact fun p m q n => (f p m).trans (f q n).symm

theorem augLinked (a : Atlas (hex s) ps [c]) (f : V → Box) :
    Linked ps (Adj c f) := by
  intro F u
  exact connected a.toDivision F (fun _ m _ n t => u _ m _ n (.inl t))

theorem degBound {r : Box → Box → Prop} (n : ps.Nodup) (m : p∈ps) (l : ¬r p p) :
    tot ps (fun q => tag (r p q))≤(ps.length:Int)-1 := by
  have u : tot ps (fun q => tag (r p q)+tag (p=q))≤tot ps (fun _ => 1) := by
    apply minTot;intro q _
    by_cases h : p=q
    · subst q;rw [no l,yes rfl];decide
    rw [no h,Int.add_zero];exact (boundsTag _).2
  rw [addTot,Net45.delta n,yes m,oneTot] at u;omega

#print axioms connected

end Dual69
