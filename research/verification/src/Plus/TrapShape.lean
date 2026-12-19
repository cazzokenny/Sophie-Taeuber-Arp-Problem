import Plus.TrapY
open Poly Peel
namespace Trap
set_option maxHeartbeats 1700000
variable {p m n : Nat} {u r s x y : Rat}

def Inside (u r x y : Rat) := 0≤x ∧ x≤u ∧ 0≤y ∧ x+y≤r
def Rect (u d x y : Rat) := 0≤x ∧ x≤u ∧ 0≤y ∧ y≤d

theorem reflect : Inside u r x (r-x-y) ↔ Inside u r x y := by unfold Inside;grind
theorem separate (w : u≤r) (v : u≤s) (e : r+s=1+u) :
    ((Rect u 1 x y ∧ x+y≤r) ↔ Inside u r x y) ∧
    ((Rect u 1 x y ∧ r≤x+y) ↔ Inside u s (u-x) (1-y)) := by
  unfold Inside Rect;grind
theorem peel {d : Rat} (l : 0<d) (w : u≤r) :
    ((Inside u (r+d) x y ∧ y≤d) ↔ Rect u d x y) ∧
    ((Inside u (r+d) x y ∧ d≤y) ↔ Inside u r x (y-d)) := by
  unfold Inside Rect;grind

def Triangle (p : Nat) := ∃ (k : Nat) (b : Rat), 0<k ∧ k<p ∧ 0<b ∧ p*b^2=6*(k:Rat)
theorem noTriangle (hp : IsPrime p) (lp : 11≤p) : ¬ Triangle p := by
  rintro ⟨k,b,l,r,z,e⟩
  obtain ⟨a,d,y,g,h⟩ := Junction.squareDen (k:=p) (i:=6*k) (Rat.le_of_lt z)
    (by rw [Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_natCast];exact e)
  have := Junction.primeFree hp d g
  rw [show d=1 by omega] at h
  have f : b=a := by simpa using h
  have u : (p:Int)∣6*k := by
    refine ⟨(a:Int)^2,?_⟩
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_natCast,Rat.intCast_ofNat,←f,e]
  have u1 := Zig.remove hp (a:=6) (fun v => by
    have := Int.le_of_dvd (show (0:Int)<6 by decide) v;omega) u
  exact Junction.nondiv l r (Int.natCast_dvd_natCast.mp u1)

def Long (p m n : Nat) (r : Rat) := 2*p*m*r=3*(m:Rat)^2+2*p*n
def Width (p m : Nat) (u : Rat) := p*u=3*(m:Rat)
theorem unique (P : 0<p) (M : 0<m) (a : Long p m n r) (b : Long p m n s) : r=s := by
  have h := Rat.mul_pos (Rat.mul_pos (by decide : (0:Rat)<2) (Rat.natCast_pos.mpr P))
    (Rat.natCast_pos.mpr M)
  unfold Long at a b
  exact canc h (by grind)

theorem threshold (P : 0<p) (M : 0<m) (W : Width p m u) (L : Long p m 1 r) :
    u<r ↔ 3*m^2<2*p := by
  have h := Rat.mul_pos (Rat.mul_pos (by decide : (0:Rat)<2) (Rat.natCast_pos.mpr P))
    (Rat.natCast_pos.mpr M)
  unfold Width at W;unfold Long at L
  have k : 2*p*m*u=6*(m:Rat)^2 := by rw [show 2*p*m*u=2*(p*u)*m by grind,W];grind
  have z : (3*m^2<2*p) ↔ (3*(m:Rat)^2<2*p) := by
    rw [←Rat.natCast_lt_natCast (a:=3*m^2) (b:=2*p)]
    simp only [Rat.natCast_mul,Rat.natCast_ofNat,Rat.natCast_pow]
  rw [z]
  constructor
  · intro e;have := Rat.mul_lt_mul_of_pos_left e h;grind
  intro e;exact small h (by grind)
#print axioms noTriangle
#print axioms threshold
end Trap
