import Plus.Step68Direction
open Poly Contact Layer68
namespace Projection68
set_option maxHeartbeats 1800000

structure Form where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq
def Form.small (f : Form) := f.a.natAbs≤18 ∧ f.b.natAbs≤36 ∧ f.c.natAbs≤18
def Form.eval (f : Form) (x y : Rat) := f.a*x^2+f.b*x*y+f.c*y^2
def Form.integral (f : Form) (u v : Int) := f.a*u^2+f.b*u*v+f.c*v^2
def Form.dx (f : Form) (x y : Rat) := 2*f.a*x+f.b*y
def Form.dy (f : Form) (x y : Rat) := f.b*x+2*f.c*y
def jac (f g : Form) (x y : Rat) := f.dx x y*g.dy x y-f.dy x y*g.dx x y
variable {x y t : Rat} {p : Nat} {u v : Int} {f g : Form}

theorem rescale (f : Form) (u v : Int) (t : Rat) :
    f.eval (u*t) (v*t)=t^2*f.integral u v := by
  unfold Form.eval Form.integral
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_pow];grind

theorem formSize (a : f.small) (u v : Int) :
    (f.integral u v).natAbs≤18*(u.natAbs+v.natAbs)^2 := by
  have q := Int.natAbs_add_le (f.a*u^2+f.b*u*v) (f.c*v^2)
  have r := Int.natAbs_add_le (f.a*u^2) (f.b*u*v)
  rw [Int.natAbs_mul,Int.natAbs_pow] at q
  simp only [Int.natAbs_mul,Int.natAbs_pow] at r
  have h := Nat.mul_le_mul_right (u.natAbs^2) a.1
  have j := Nat.mul_le_mul_right v.natAbs (Nat.mul_le_mul_right u.natAbs a.2.1)
  have k := Nat.mul_le_mul_right (v.natAbs^2) a.2.2
  unfold Form.integral
  rw [show 18*(u.natAbs+v.natAbs)^2=
    18*u.natAbs^2+36*u.natAbs*v.natAbs+18*v.natAbs^2 by grind]
  omega

theorem boundDirection (a : f.small) (b : g.small) (d : f≠g)
    (k : u.natAbs.Coprime v.natAbs) (e : f.integral u v=g.integral u v) :
    u.natAbs+v.natAbs≤108 := by
  unfold Form.integral at e
  apply primitiveBound (a:=f.a-g.a) (b:=f.b-g.b) (c:=f.c-g.c) k (by grind)
  · cases f;cases g;grind
  · have := Int.natAbs_sub_le f.a g.a;unfold Form.small at *;omega
  · have := Int.natAbs_sub_le f.b g.b;unfold Form.small at *;omega
  have := Int.natAbs_sub_le f.c g.c;unfold Form.small at *;omega

theorem pairBound (hp : IsPrime p) (a : f.small) (b : g.small) (d : f≠g)
    (e : (p:Rat)*f.eval x y=6) (r : (p:Rat)*g.eval x y=6) : p≤209952 := by
  by_cases z : p≤6
  · omega
  obtain ⟨u,v,t,k,i,j⟩ := primitive x y
  rw [i,j,rescale,←Rat.mul_assoc] at e r
  have eq : f.integral u v=g.integral u v := by
    have s : (p:Rat)*t^2≠0 := by intro h;rw [h] at e;grind
    apply Rat.intCast_inj.mp
    have q := Rat.inv_mul_cancel _ s
    calc
      _ = ((p:Rat)*t^2)⁻¹*6 := by rw [←e,←Rat.mul_assoc,q];grind
      _ = _ := by rw [←r,←Rat.mul_assoc,q];grind
  have t₁ := poleDvd hp (by omega) e
  have t₂ := formSize a u v
  have t₃ := Nat.mul_le_mul_left 18 (Nat.pow_le_pow_left (boundDirection a b d k eq) 2)
  have nz : f.integral u v≠0 := by intro n;rw [n] at e;grind
  exact Nat.le_trans (Nat.le_of_dvd (by omega) t₁) (Nat.le_trans t₂ t₃)

theorem pairSingular (hp : IsPrime p) (big : 209952<p) (a : f.small) (b : g.small)
    (e : (p:Rat)*f.eval x y=6) (r : (p:Rat)*g.eval x y=6) :
    f=g ∧ jac f g x y=0 := by
  have s : f=g := Classical.byContradiction fun d => Nat.not_lt_of_ge (pairBound hp a b d e r) big
  subst g;unfold jac;exact ⟨rfl,by grind⟩

def fromMatrix (a b c d : Int) : Form := ⟨a,b+c,d⟩
theorem entries {a b c d : Int} (x : a.natAbs≤18) (y : b.natAbs≤18)
    (z : c.natAbs≤18) (v : d.natAbs≤18) : (fromMatrix a b c d).small := by
  have := Int.natAbs_add_le b c
  exact ⟨x,by simp only [fromMatrix];omega,v⟩
end Projection68
