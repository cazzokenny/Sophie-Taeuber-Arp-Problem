import Plus.NetSector
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}

variable {s a b e f : Int} {k : Nat} {ps : List Box} {F : Gates} {x y z : V} {i j : D}

open Trident
def UnitArm (F : Gates) (a b e : Int) :=
  Wall F ⟨a,b⟩ E ⟨e,b⟩ ∧ Beam F ⟨a,b⟩ L ∧ Beam F ⟨a,b⟩ S ∧ Beam F ⟨e,b⟩ R

theorem armPrices (g : Meter s k F) (h : UnitArm F a b e)
    (l : Junction.inside s a b) (r : Junction.inside s e b) {x y z : Rat}
    (u : x*s=(a:Rat)) (v : y*s=(b:Rat)) (w : z*s=(e:Rat)) :
    properFee k (tip x y) ∧ properFee k (Trident.mid x y z) := by
  have lo := Rat.intCast_pos.mpr g.pos
  obtain ⟨t,i,j,n⟩ := h
  exact ⟨toFee lo (scaledTip lo u v) (tipPaid g l i j),
    toFee lo (scaledMiddle lo u v w) (midPaid g l r j n t)⟩

theorem tripleBlock (g : Meter s k F) (p : IsPrime k) (m : 11≤k)
    (h : UnitArm F a b e) (j : Wall F ⟨e,b⟩ N ⟨e,f⟩)
    (u : Beam F ⟨e,f⟩ E) (v : Beam F ⟨e,f⟩ L)
    (l : Junction.inside s a b) (r : Junction.inside s e b) (t : Junction.inside s e f) : False := by
  have lo := Rat.intCast_pos.mpr g.pos
  let norm := fun t : Int => (t:Rat)/s
  have scale (t : Int) : norm t*s=(t:Rat) := Rat.div_mul_cancel (by grind)
  have neg (t : Int) : -norm t*s=((-t:Int):Rat) := by
    rw [Rat.intCast_neg,←scale t];grind
  have mono (i j : Int) (w : i<j) : norm i<norm j := by
    apply Peel.small lo;rw [scale,scale];exact Rat.intCast_lt_intCast.mpr w
  have path : Path (norm a) (norm b) (norm e) (norm f) :=
    ⟨toInside lo (scale a) (scale b) l,toInside lo (scale e) (scale b) r,
      toInside lo (scale e) (scale f) t,mono _ _ h.1.1.2,mono _ _ j.1.2⟩
  obtain ⟨x,y⟩ := armPrices g h l r (scale a) (scale b) (scale e)
  have rev (i j : Int) (w : Junction.inside s i j) : Junction.inside s (-j) (-i) := by
    unfold Junction.inside at *;omega
  have second : UnitArm (rf F) (-f) (-e) (-b) :=
    ⟨(j.back g.loc).reflect,v.reflect,u.reflect,h.2.2.2.reflect⟩
  obtain ⟨z,w⟩ := armPrices g.reflect second (rev _ _ t) (rev _ _ r) (neg f) (neg e) (neg b)
  exact noTripleY p m path ⟨x,y,w,z⟩

def Parallel (F : Gates) (a b e : Int) := UnitArm F a b e ∧ Beam F ⟨e,b⟩ N
theorem Parallel.swap (g : Meter s k F) (t : Parallel F a b e) : Parallel (negF F) (-e) (-b) (-a) := by
  obtain ⟨⟨j,u,v,w⟩,i⟩ := t
  exact ⟨⟨(j.back g.loc).neg,w.neg,i.neg,u.neg⟩,v.neg⟩

end Net45
