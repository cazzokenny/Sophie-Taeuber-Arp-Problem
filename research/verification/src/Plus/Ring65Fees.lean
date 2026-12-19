import Plus.Ring65Sides
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

def Charge (s : Int) (k m : Nat) (p : Box) :=
  0<m ∧ m<k ∧ (k:Int)*p.area=6*(m:Int)*s^2

def Weights (s : Int) (k : Nat) (a b c d e : Box) :=
  ∃i j l m n : Nat, i+j+l+m+n=k ∧ Charge s k i a ∧ Charge s k j b ∧
    Charge s k l c ∧ Charge s k m d ∧ Charge s k n e

theorem fees {a b c d e : Box} (z : 0<s)
    (p : ∀q∈[a,b,c,d,e],Valid s k q) (h : Covers (hex s) [a,b,c,d,e]) :
    Weights s k a b c d e := by
  have u : (hex s).ok := by simp only [hex,Box.ok];omega
  have t := Few.areaSum u (fun q m => (p q m).1) h
  simp only [Poly.Edge.agg,show (hex s).area=6*s^2 by simp only [hex,Box.area];grind] at t
  obtain ⟨i,hi,li,ei⟩ := (p a (by simp)).2
  obtain ⟨j,hj,lj,ej⟩ := (p b (by simp)).2
  obtain ⟨l,hl,ll,el⟩ := (p c (by simp)).2
  obtain ⟨m,hm,lm,em⟩ := (p d (by simp)).2
  obtain ⟨n,hn,ln,en⟩ := (p e (by simp)).2
  refine ⟨i,j,l,m,n,?_,⟨hi,li,ei⟩,⟨hj,lj,ej⟩,⟨hl,ll,el⟩,⟨hm,lm,em⟩,⟨hn,ln,en⟩⟩
  unfold Junction.weight at ei ej el em en
  have w : ((i:Int)+j+l+m+n-k)*(6*s^2)=0 := by grind
  have pos : 0<6*s^2 := by
    rw [show s^2=s*s by grind];exact Int.mul_pos (by decide) (Int.mul_pos z z)
  rcases Int.mul_eq_zero.mp w with h|h <;> omega

/-- The four integral vertices, the actual parent scale, five explicit
boxes and the required positive weights. No graph or gates remain. -/
def System (s : Int) (k : Nat) (j a b c z : D) :=
  ∃v w x y,Inside s v w x y j ∧ Covers (hex s) (faces s v w x y j a b c z) ∧
    (∀q∈faces s v w x y j a b c z,q.ok) ∧
    Weights s k (center v w x) (region s v w E a b) (region s w x j b c)
      (region s x y W c z) (region s y v S z a)

#print axioms fees

end Ring65
