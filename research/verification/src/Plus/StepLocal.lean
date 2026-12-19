import Plus.StepDrop
open Poly Peel
namespace Gaps05
set_option maxHeartbeats 1400000
variable {p : Nat} {i j : Int} {x y z a : Rat}

def Gaps (p : Nat) (i j : Int) := ∃ x y z : Rat, 0<x ∧ 0<y ∧ 0<z ∧
    y^2-x^2=6*i*p ∧ z^2-y^2=6*j*p

theorem integral (f : y^2-x^2=6*i*p) (g : z^2-y^2=6*j*p) :
    ∃ t, Trial p i j t := by
  obtain ⟨t,u,⟨⟨a,l⟩,⟨b,m⟩⟩,⟨c,n⟩⟩ := (((clearRat x).both (clearRat y)).both (clearRat z)).some
  unfold sc at l m n
  refine ⟨t.toNat,by omega,a,b,c,?_,?_⟩ <;>
    rw [Int.toNat_of_nonneg (by omega)] <;> apply Rat.intCast_inj.mp <;>
    simp only [Rat.intCast_sub,Rat.intCast_pow,Rat.intCast_mul,Rat.intCast_ofNat,
      Rat.intCast_natCast,l,m,n] <;> grind

theorem noGaps (h : Parameters p i j) (cell : small (p%24) i j=true) :
    ¬Gaps p i j := by
  rintro ⟨_,_,_,_,_,_,f,g⟩
  exact impossible h cell (integral f g)

/-- Doubled areas for the two adjacent trapezoids. The three bases are
ordered from the short end, and a is the rational weight scale. -/
structure Adjacent (p : Nat) (i j : Int) (a x y z : Rat) : Prop where
  scale : 0<a
  short : 0<x
  middle : x<y
  long : y<z
  first : p*(y^2-x^2)=6*i*a^2
  second : p*(z^2-y^2)=6*j*a^2

theorem Adjacent.gaps (r : Adjacent p i j a x y z) (lp : 11≤p) :
    Gaps p i j := by
  have n := r.scale
  have w := Rat.mul_pos (Rat.natCast_pos.mpr (show 0<p by omega)) (Rat.inv_pos.mpr n)
  have q := r.short
  have s := r.middle
  have t := r.long
  have scale (u v : Rat) (k : Int) (e : p*(v^2-u^2)=6*k*a^2) :
      (v*(p*a⁻¹))^2-(u*(p*a⁻¹))^2=6*k*p := by
    apply canc (Rat.mul_pos n n)
    have b := Rat.mul_inv_cancel a (by grind)
    rw [show ((v*(p*a⁻¹))^2-(u*(p*a⁻¹))^2)*(a*a) =
        p*(p*(v^2-u^2))*(a*a⁻¹)^2 by grind,b,e]
    grind
  exact ⟨_,_,_,Rat.mul_pos q w,Rat.mul_pos (by grind : 0<y) w,
    Rat.mul_pos (by grind : 0<z) w,scale x y _ r.first,scale y z _ r.second⟩

theorem fourIff (h : Parameters p i j) :
    size (p%24) i j=4 ↔ small (p%24) i j=true := by
  have e := List.all_eq_true.mp (List.all_eq_true.mp fourCells _
    (residue h.prime h.large)) _ h.pair
  change ((size (p%24) i j == 4) == small (p%24) i j)=true at e
  rw [←beq_iff_eq.mp e,beq_iff_eq]

theorem obstruction (h : Parameters p i j) (k : size (p%24) i j=4) :
    ¬ Adjacent p i j a x y z :=
  fun r => noGaps h ((fourIff h).mp k) (r.gaps h.large)

theorem singles (hp : IsPrime p) (lp : 11≤p) (k : p%24=7 ∨ p%24=11 ∨ p%24=19) :
    ¬ Adjacent p 1 1 1 x y z := by
  have h : Parameters p 1 1 := ⟨hp,lp,by decide,by decide,by decide,by decide⟩
  apply obstruction h
  apply (fourIff h).mpr
  rcases k with k|k|k <;> rw [k] <;> decide
#print axioms obstruction
#print axioms singles
end Gaps05
