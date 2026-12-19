import Plus.StepNarrowResult
open Poly hiding L R
open HalfNet HalfNet.D Net45 Junction
namespace Narrow04
set_option maxHeartbeats 4000000
variable {p q : Box} {v w u : V} {d : D} {s a b e : Int} {k : Nat}
variable {ps qs : List Box} {F : Gates} {x y z : V} {i j : D} {c : Graph} {cs : List Graph}

theorem noWedgeTen (g : Meter s 10 F)
    (u : Deep (hex s) x) (v : Deep (hex s) y) (w : Deep (hex s) z)
    (i : Wall F x E y) (j : Wall F y L z) (l : Wall F z S x) : False := by
  obtain ⟨a,b⟩ := x;obtain ⟨e,c⟩ := y;obtain ⟨t,f⟩ := z
  have eq : b=c := i.1.1;subst c
  have eq : t=a := l.1.1;subst t
  have h := wedgePaid g u v w i j l

  obtain ⟨n,i,j,r⟩ := h
  apply Ten04.noSquareMass (t:=e-a) g.pos i j
  unfold weight at r
  rw [show (wedge a b e).area=(e-a)^2 by simp only [wedge,Box.area];grind] at r
  exact r

theorem noDeltaTen (d : D) :
    ∀{F : Gates} {x y z : V} {i j : D},Meter s 10 F →
    Deep (hex s) x → Deep (hex s) y → Deep (hex s) z →
    Wall F x d y → Wall F y i z → Wall F z j x → rev d≠i → rev j≠d → False := by
  induction d using fromEast with
  | h =>
    intro F x y z i j g u v w t l r h e
    rcases triangleDirs t.1 l.1 r.1 h e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact noWedgeTen g u v w t l r
    exact noWedgeTen g.neg (dneg v) (dneg u) (dneg w) (t.back g.loc).neg
      (r.back g.loc).neg (l.back g.loc).neg
  | t d ih =>
    intro F x y z i j g u v w t l r h e
    apply ih g.rot (dspin u) (dspin v) (dspin w) t.rot l.rot r.rot <;>
      rw [commute] <;> intro q <;> have := congrArg prev q <;> simp only [pn] at this <;> contradiction

theorem regular (u : Index k) (g : Dissection s k ps)
    (a : Atlas (hex s) qs cs) (j : Joins ps qs) (l : 2≤qs.length) (m : c∈cs) :
    Regular c := by
  have v := measuring a.toDivision g.side (joinsPaid (Join20.equalOfPerfect g) a.toDivision j l)
  obtain ⟨z,y⟩ := clean u g
  have h := inheritsY j y
  rcases u.range with rfl|⟨p,b⟩
  · have t := a.placed _ m
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro x n i L R
      exact z ⟨x,t.core _ n,i,fun _ k e => beamOf a m L _ k (joinsGate j e),
        fun _ k e => beamOf a m R _ k (joinsGate j e)⟩
    · intro x n i L R T
      exact h _ (t.core _ n) i (beamOf a m L) ⟨beamOf a m R,beamOf a m T⟩
    intro x n y w z d i j u l r v1 e _ b
    exact noDeltaTen i v (t.core _ n) (t.core _ w) (t.core _ d)
      (sideWall a m l) (sideWall a m r) (sideWall a m v1) e b
  exact primeRegular a v p b h m

/-- The graph is supplied only for the five-region classification. -/
theorem fiveOnly (u : Index k) (g : Dissection s k ps)
    (b : Division (hex s) qs) (j : Joins ps qs) (a : Drawing s qs cs)
    (l : 2≤qs.length) (f : qs.length≤5) :
    qs.length=5 ∧ ∃c,cs=[c] ∧ (Cycle4 c ∨ k=10 ∧ Path3 c) := by
  have n := atLeastFive u g b j l
  have m : qs.length=5 := by omega
  rcases u.range with rfl|⟨p,w⟩
  · rcases a with ⟨x,n,i,r,t⟩|a
    · exact ((clean u g).1 ⟨_,n,i,fun _ m e => r _ m (joinsGate j e),
        fun _ m e => t _ m (joinsGate j e)⟩).elim
    obtain ⟨c,e,u⟩ := sharpened a (fun _ o => regular u g a j l o) l f
    rcases u with ⟨y,_⟩|⟨_,t|t⟩
    · omega
    · exact ⟨m,c,e,.inr ⟨rfl,t⟩⟩
    exact ⟨m,c,e,.inl t⟩
  obtain ⟨_,c,e,y⟩ := onlyCycle p w g.side b a (joinsPaid (Join20.equalOfPerfect g) b j l)
    (inheritsY j (clean u g).2) l f
  exact ⟨m,c,e,.inl y⟩
#print axioms fiveOnly

end Narrow04
