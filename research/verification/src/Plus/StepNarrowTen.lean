import Plus.StepTenY
open Poly hiding L R
open HalfNet HalfNet.D Net45 Junction
namespace Narrow04
set_option maxHeartbeats 4000000
variable {p q : Box} {v w u : V} {d : D} {s a b e : Int} {k : Nat}
variable {ps qs : List Box} {F : Gates} {x y z : V} {i j : D} {c : Graph} {cs : List Graph}
open Trident
theorem p5 : IsPrime 5 := by
  refine ⟨by decide,?_⟩
  intro a l h
  rcases (show a=2 ∨ a=3 ∨ a=4 by omega) with rfl|rfl|rfl <;> decide

theorem topTen (g : Meter s 10 F)
    (c : Parallel F a b e) (l : Junction.inside s a b) (r : Junction.inside s e b)
    (o : 0≤b) : False := by
  have lo := Rat.intCast_pos.mpr g.pos
  let norm := fun t : Int => (t:Rat)/s
  have scale (t : Int) : norm t*s=(t:Rat) := Rat.div_mul_cancel (by grind)
  have neg (t : Int) : -norm t*s=((-t:Int):Rat) := by
    rw [Rat.intCast_neg,←scale t];grind
  have lt : norm a<norm e := by
    apply Peel.small lo;rw [scale,scale];exact Rat.intCast_lt_intCast.mpr c.1.1.1.2
  have h : 0≤norm b := by
    apply Rat.le_of_mul_le_mul_right _ lo;rw [scale];have := Rat.intCast_nonneg.mpr o;grind
  obtain ⟨x,y⟩ := armPrices g c.1 l r (scale a) (scale b) (scale e)
  obtain ⟨z,t⟩ := armPrices g.neg (c.swap g).1 (reflectInside r) (reflectInside l) (neg e) (neg b) (neg a)
  have j := parallelAdmits (toInside lo (scale a) (scale b) l)
    (toInside lo (scale e) (scale b) r) lt h x y z t

  have h0 := (Fork.primeMultiples (d:=2) p5 (by decide) (by decide) (by decide)).mp j
  exact (by decide : 2*5≠14) h0

theorem doubleTen (g : Meter s 10 F)
    (c : Parallel F a b e) (l : Junction.inside s a b) (r : Junction.inside s e b) : False := by
  by_cases t : 0≤b
  · exact topTen g c l r t
  exact topTen g.neg (c.swap g) (reflectInside r) (reflectInside l) (by omega)
theorem twinTen (d : D) :
    ∀{F : Gates} {x y : V}, Meter s 10 F → Deep (hex s) x → Deep (hex s) y →
    Wall F x d y → Arms F x d → Arms F y (rev d) → False := by
  induction d using fromEast with
  | h =>
    rintro F ⟨a,b⟩ ⟨e,f⟩ g u v t l r
    have j : b=f := t.1.1;subst f
    exact doubleTen g ⟨⟨t,l.1,l.2,r.1⟩,r.2⟩ u v
  | t d ih =>
    intro F x y g u v t l r
    exact ih g.rot (dspin u) (dspin v) t.rot l.rot (by rw [commute];exact r.rot)

end Narrow04
