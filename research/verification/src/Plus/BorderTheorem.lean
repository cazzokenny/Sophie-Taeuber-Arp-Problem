import Plus.BorderChain
open Poly Poly.Edge Rail20
open Cut20
namespace Border19
set_option maxHeartbeats 3300000
set_option linter.unusedSectionVars false
variable {p m : Nat} {s k t a b x y u v r z i j n w : Int} {ps ds : List Box} {q C D : Box} {c : Cell}
variable {up : Bool}


/-- The prescription is a tile of the common area together with the width equation.
The lower z support is determined, not an extra free assumption. -/
structure Fixed (p m : Nat) (s k t : Int) (ps : List Box) : Prop where
  grid : EqualGrid s p (tiles s k t ps)
  size : 5≤p
  small : p=3*m+1 ∨ p=3*m+2
  unit : (p:Int)*(s-k)=3*m*s

structure Separated (m : Nat) (s k t : Int) (ps : List Box) : Prop where
  prescribed : Poly.sides (cap s k t)=5
  depth : (p' : Nat) → EqualGrid s p' (tiles s k t ps) →
    (p':Int)*(2*(s+k)*(k-t)-k^2)=6*s^2
  upper : Covers (U s k) (team true ps) ∧ (team true ps).length=m
  lower : Covers (V s k) (team false ps) ∧ (team false ps).length=m
  remainder : Covers (E s k t) (rest ps)
  links : ∃ l,(exceptions ps).Perm l ∧ Chain (-s) 0 k l

theorem forced (H : Setup p m s k t ps) : Separated m s k t ps := by
  refine ⟨capFive H,?_,⟨upperCover H,(sealArm H (topPacked H)).1⟩,
    ⟨lowerCover H,(sealArm H (bottomPacked H)).1⟩,restCover H,chain H⟩
  intro p' g;rw [←pinArea];exact g.areas _ (by simp [tiles])

theorem singleSign (h : Fixed p m s k t ps) (e : exceptions ps=[D]) :
    Setup p m s k t ps ∧ loss D=k := by
  have x := h.unit
  rw [Int.mul_sub] at x
  have r : (p:Int)*k=s ∨ (p:Int)*k=2*s := by
    rcases h.small with i|i
    · left;rw [show (p:Int)=3*(m:Int)+1 by omega] at x ⊢;grind
    right;rw [show (p:Int)=3*(m:Int)+2 by omega] at x ⊢;grind
  have i := h.grid.side;have := h.size
  have j : 0<k := Int.pos_of_mul_pos_right (a:=(p:Int)) (by omega) (by omega)
  have v : ¬para (cap s k t) := by
    intro n
    have := parZero (h.grid.ok _ (by simp [tiles])) n
    simp only [loss,bot,tip,cap] at this;omega
  have E : exceptions (tiles s k t ps)=[cap s k t,D] := by
    rw [show exceptions (tiles s k t ps)=cap s k t::exceptions ps by
      simp [exceptions,tiles,v],e]
  have L : loss D=k := by
    have a := (threeCounts h.grid 0).1
    rw [E,agg,agg,agg,diff,diff] at a
    simp only [cap,loss,bot,tip] at a ⊢;omega
  refine ⟨⟨h.grid,h.size,h.small,h.unit,?_⟩,L⟩
  intro q n
  by_cases z : para q
  · exact .inl z
  have b : q∈exceptions ps := by simp [exceptions,n,z]
  rw [e,List.mem_singleton] at b;subst q;exact .inr (by omega)

/-- Study 19, separation and automatic orientation. No prime or
uniqueness hypothesis and no restriction on the contacts between tiles. -/
theorem separation (h : Fixed p m s k t ps) :
    ((∀ q∈ps,¬para q → tip q<bot q) → Separated m s k t ps) ∧
    (∀ d,exceptions ps=[d] → tip d<bot d ∧ Separated m s k t ps ∧
      d.c= -s ∧ d.e= -s ∧ d.b=k ∧ d.f=d.a+d.d ∧ Poly.sides d=5) := by
  constructor
  · intro w
    apply forced (p:=p)
    refine ⟨h.grid,h.size,h.small,h.unit,?_⟩
    intro q n;by_cases v : para q
    · exact .inl v
    exact .inr (by have := w q n v;unfold loss;omega)
  intro d n
  obtain ⟨v,f⟩ := singleSign h n
  exact ⟨by have := short v;unfold loss at f;omega,forced v,oneShape v n⟩

end Border19
