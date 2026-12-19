import Plus.Gate66Packet
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66
set_option maxHeartbeats 2000000
variable {k : Nat} {s a b c d x y : Int} {w : Five} {t : Shape} {z : Flags}

theorem assignScale (h : (evaluateFive t z s a b c d).assign s k w) (g : Int) :
    (evaluateFive t z (g*s) (g*a) (g*b) (g*c) (g*d)).assign (g*s) k w := by
  have hh : ∀u : Charges,u.assign s k w →
      (Charges.mk (g^2*u.center) (g^2*u.bottom) (g^2*u.right) (g^2*u.top) (g^2*u.left)).assign (g*s) k w :=
    fun _ r => ⟨scaleFee r.1 _,scaleFee r.2.1 _,scaleFee r.2.2.1 _,scaleFee r.2.2.2.1 _,scaleFee r.2.2.2.2 _⟩
  have p := hh _ h
  suffices e : evaluateFive t z (g*s) (g*a) (g*b) (g*c) (g*d) =
      let q := evaluateFive t z s a b c d
      Charges.mk (g^2*q.center) (g^2*q.bottom) (g^2*q.right) (g^2*q.top) (g^2*q.left) by rw [e];exact p
  cases t <;> simp only [evaluateFive,←Int.mul_add,branchSquare,Charges.mk.injEq] <;>
    refine ⟨?_,?_,?_,?_,?_⟩ <;> grind

def Position (k : Nat) (w : Five) (t : Shape) (z : Flags) (x y X Y : Int) :=
  let q := evaluateFive t z (sideH k x y) X Y (rightH k t w.center x y X) (topH k x Y)
  q.bottom=24*(k:Int)*w.bottom*x^2*y^2 ∧
  q.right=24*(k:Int)*w.right*x^2*y^2 ∧ q.top=24*(k:Int)*w.top*x^2*y^2

theorem clearCharge {i : Nat} {f : Int} (u : Fee (sideH k x y) k i f) :
    f=24*(k:Int)*i*x^2*y^2 := by
  have a := u.1
  have b := u.2.1
  apply Int.eq_of_mul_eq_mul_left (by omega : (k:Int)≠0)
  rw [u.2.2]
  unfold sideH;grind

theorem makePosition (h : (evaluateFive t z s a b c d).assign s k w) :
    Position k w t z (d-b) s (2*(k:Int)*(d-b)*a) (2*(k:Int)*(d-b)*b) := by
  have e := h.1.2.2
  rw [amount] at e
  have p := assignScale h (2*(k:Int)*(d-b))
  have u : rightH k t w.center (d-b) s (2*k*(d-b)*a)=2*k*(d-b)*c := by
    unfold rightH;grind
  have v : topH k (d-b) (2*k*(d-b)*b)=2*k*(d-b)*d := by unfold topH;grind
  rw [←u,←v] at p
  exact ⟨clearCharge p.2.1,clearCharge p.2.2.1,clearCharge p.2.2.2.1⟩

def Good (k : Nat) (w : Five) (t : Shape) (z : Flags) (x y : Int) :=
  ∃a b c d, x=d-b ∧ inCell t z y a b c d ∧ (evaluateFive t z y a b c d).assign y k w

theorem existsPosition (u : gets k t z w) :
    ∃x y X Y,0<y ∧ 0<x ∧ x<2*y ∧ Good k w t z x y ∧ Position k w t z x y X Y := by
  obtain ⟨s,a,b,c,d,cell,paid⟩ := u
  obtain ⟨m,n,j⟩ := heightBounds cell
  exact ⟨_,_,_,_,m,n,j,⟨_,_,_,_,rfl,cell,paid⟩,makePosition paid⟩

def Projected (k : Nat) (w : Five) (t : Shape) (z : Flags) (deg : Nat) (p : Packet) :=
  ∀x y X Y, Position k w t z x y X Y → Tracks x y deg 0 p

theorem screen {deg : Nat} {p : Packet}
    (h : Projected k w t z deg p) (test : Obligation deg p) : ¬ gets k t z w := by
  intro g
  obtain ⟨x,y,X,Y,m,n,j,_,q⟩ := existsPosition g
  exact test _ _ m n j (h x y X Y q)
#print axioms makePosition
#print axioms screen
end Gate66
