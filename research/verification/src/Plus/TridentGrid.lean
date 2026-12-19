import Plus.TridentArea
open Poly Poly.Edge
namespace Trident
set_option maxHeartbeats 2100000
variable {s a b c d : Int} {p : Nat} {ps : List Box} {x y z : Rat}

theorem armFees (g : EqualGrid s p ps) (h : Arm ps a b c)
    (f : Junction.inside s a b) (k : Junction.inside s c b) (l : a<c)
    (u : x*s=(a:Rat)) (v : y*s=(b:Rat)) (w : z*s=(c:Rat)) :
    properFee p (tip x y) ∧ properFee p (mid x y z) := by
  have lo := Rat.intCast_pos.mpr g.side
  obtain ⟨I,J⟩ := twoWeights g h f k l
  exact ⟨toFee lo (scaledTip lo u v) I,toFee lo (scaledMiddle lo u v w) J⟩

/-- From five empty rays and two empty links in a lattice dissection
to the four rational identities, without adding weight hypotheses. -/
theorem gridFees (g : EqualGrid s p ps) (h : TripleY s ps a b c d) :
    ∃ x y z w, Path x y z w ∧ Fits p x y z w := by
  have lo := Rat.intCast_pos.mpr g.side
  let norm := fun t : Int => (t:Rat)/s
  have scale (t : Int) : norm t*s=(t:Rat) := Rat.div_mul_cancel (by grind)
  have neg (t : Int) : -norm t*s=((-t:Int):Rat) := by
    rw [Rat.intCast_neg,←scale t];grind
  have mono (i j : Int) (l : i<j) : norm i<norm j := by
    apply Peel.small lo;rw [scale,scale];exact Rat.intCast_lt_intCast.mpr l
  refine ⟨norm a,norm b,norm c,norm d,?_,?_⟩
  · exact ⟨toInside lo (scale a) (scale b) h.first,toInside lo (scale c) (scale b) h.middle,
      toInside lo (scale c) (scale d) h.last,mono _ _ h.east,mono _ _ h.north⟩
  obtain ⟨l,m⟩ := armFees g h.start h.first h.middle h.east (scale a) (scale b) (scale c)
  have rev (i j : Int) (k : Junction.inside s i j) : Junction.inside s (-j) (-i) := by
    unfold Junction.inside at *;omega
  obtain ⟨r,n⟩ := armFees (reversedGrid g) h.reverseArm (rev _ _ h.last)
    (rev _ _ h.middle) (by have := h.north;omega) (neg d) (neg c) (neg b)
  exact ⟨l,m,n,r⟩

/-- Study 05.13 at grid level. The dissection may contain congruent tiles. -/
theorem noTripleYGrid (hp : IsPrime p) (lp : 11≤p) (g : EqualGrid s p ps) :
    ¬TripleY s ps a b c d := by
  intro h
  obtain ⟨_,_,_,_,v,f⟩ := gridFees g h
  exact noTripleY hp lp v f
end Trident
