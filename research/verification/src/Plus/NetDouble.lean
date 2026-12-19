import Plus.NetRoof
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}

variable {s a b e f : Int} {k : Nat} {ps : List Box} {F : Gates} {x y z : V} {i j : D}

open Trident
theorem reflectInside (h : Junction.inside s a b) : Junction.inside s (-a) (-b) := by
  unfold Junction.inside at *;omega

theorem topDouble (g : Meter s k F) (p : IsPrime k) (m : 11≤k)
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
  have d := Fork.primeMultiples (d:=1) p (by omega) (by decide) (by decide)
  rw [Nat.one_mul] at d
  have := d.mp j
  exact p.2 2 (by decide) (by omega) (by omega)

theorem doubleBlock (g : Meter s k F) (p : IsPrime k) (m : 11≤k)
    (c : Parallel F a b e) (l : Junction.inside s a b) (r : Junction.inside s e b) : False := by
  by_cases t : 0≤b
  · exact topDouble g p m c l r t
  exact topDouble g.neg p m (c.swap g) (reflectInside r) (reflectInside l) (by omega)

theorem fromEast (P : D → Prop) (h : P E) (t : ∀i,P (nxt i) → P i) (j : D) : P j := by
  have u := t R h;have v := t S u;have w := t W v;have x := t L w;have y := t N x
  cases j <;> assumption

def Arms (F : Gates) (x : V) (d : D) :=
  Beam F x (nxt (nxt d)) ∧ Beam F x (rev (nxt d))
theorem Arms.rot (t : Arms F x i) : Arms (rotate F) (spin x) (nxt i) := by
  exact ⟨t.1.rot,by rw [show rev (nxt (nxt i))=nxt (rev (nxt i)) by cases i <;> rfl];exact t.2.rot⟩
theorem commute (i : D) : rev (nxt i)=nxt (rev i) := by cases i <;> rfl

theorem blockTwin (p : IsPrime k) (m : 11≤k) (d : D) :
    ∀{F : Gates} {x y : V}, Meter s k F → Deep (hex s) x → Deep (hex s) y →
    Wall F x d y → Arms F x d → Arms F y (rev d) → False := by
  induction d using fromEast with
  | h =>
    rintro F ⟨a,b⟩ ⟨e,f⟩ g u v t l r
    have j : b=f := t.1.1;subst f
    exact doubleBlock g p m ⟨⟨t,l.1,l.2,r.1⟩,r.2⟩ u v
  | t d ih =>
    intro F x y g u v t l r
    exact ih g.rot (dspin u) (dspin v) t.rot l.rot (by rw [commute];exact r.rot)

end Net45
