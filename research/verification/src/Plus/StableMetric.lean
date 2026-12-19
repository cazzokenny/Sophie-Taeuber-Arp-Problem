import Plus.Simple
import Plus.GroupBlocks
open Std Lean.Grind LinearProof Frames39 Frames39.Grouping
open Poly.Spectrum (Triple tadd normD dotD MatrixData posD csD)
namespace Stable25
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {I K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

abbrev Turn (K : Type) := Triple K → Triple K

/-- An arbitrary group of linear D-isometries. No finiteness of the
group is used. The chosen inverses need only satisfy the two identities. -/
structure Moves (K : Type) [Field K] where
  ok : Turn K → Prop
  unit : ok id
  comp : ∀ {u v}, ok u → ok v → ok (u ∘ v)
  inv : Turn K → Turn K
  closed : ∀ {u}, ok u → ok (inv u)
  left : ∀ {u}, ok u → ∀ x, inv u (u x) = x
  right : ∀ {u}, ok u → ∀ x, u (inv u x) = x
  linear : ∀ {u}, ok u → ∀ x y t, u (tadd x t y) = tadd (u x) t (u y)
  iso : ∀ {u}, ok u → ∀ x, normD (u x) = normD x

def minus (x y : Triple K) := tadd x (-1) y
def delta (a b : K) (x y : Triple K) := (a-b)^2-normD (minus x y)

theorem definite {x y : Triple K} (h : normD (minus x y)=0) : x=y := by
  have := OrderedRing.sq_nonneg (a:=x.1-y.1)
  have := OrderedRing.sq_nonneg (a:=x.2.1-y.2.1)
  have := OrderedRing.sq_nonneg (a:=x.2.2-y.2.2)
  simp only [normD,minus,tadd] at h
  have e : (x.1-y.1)^2+3*(x.2.1-y.2.1)^2+3*(x.2.2-y.2.2)^2=0 := by grind
  have aux (a b : K) (z : (a-b)^2≤0) : a=b := by
    by_cases u : a-b=0
    · grind
    have := OrderedRing.sq_pos u;grind
  exact Prod.ext (aux _ _ (by grind)) (Prod.ext (aux _ _ (by grind)) (aux _ _ (by grind)))

theorem deltaSym (a b : K) (u v : Triple K) : delta a b u v=delta b a v u := by
  simp only [delta,normD,minus,tadd];grind

theorem transform {G : Moves K} {u : Turn K} (g : G.ok u) (a b : K) (x y : Triple K) :
    delta a b (u x) (u y)=delta a b x y := by
  unfold delta minus;rw [←G.linear g,G.iso g]

theorem tangent {z d : K} {u v : Triple K} (h : normD u<z^2)
    (e : z*d=dotD u v) : d^2≤normD v ∧ (normD v≤d^2 → d=0 ∧ normD v=0) := by
  have n := posD v
  have m : z^2*d^2≤normD u*normD v := by
    rw [show z^2*d^2=(z*d)^2 by grind,e];exact csD u v
  have f (w : normD v≤d^2) : d=0 := by
    by_cases k : d=0
    · exact k
    have := OrderedRing.mul_lt_mul_of_pos_right h (OrderedRing.sq_pos k)
    have := OrderedRing.mul_le_mul_of_nonneg_left w (posD u)
    grind
  by_cases w : normD v≤d^2
  · have eq := f w;subst d
    rw [show (0:K)^2=0 by grind] at w ⊢;grind
  grind

theorem equalSign {a b : K} {u v : Triple K} (pa : 0<a) (pb : 0<b)
    (p : 0<a^2-normD u) (s : a^2-normD u=b^2-normD v) :
    delta a b u v≤0 ∧ (delta a b u v=0 → a=b ∧ u=v) := by
  have z := MatrixData.crossStrict a b u v p (by grind) (OrderedRing.mul_pos pa pb)
  have m : normD (tadd u 1 v)<(a+b)^2 := by
    simp only [normD,tadd,dotD] at *;grind
  have n : (a+b)*(a-b)=dotD (tadd u 1 v) (minus u v) := by
    simp only [normD,tadd,dotD,minus] at *;grind
  obtain ⟨l,r⟩ := tangent m n
  unfold delta
  refine ⟨by grind,fun e => ?_⟩
  obtain ⟨x,y⟩ := r (by grind)
  exact ⟨by grind,definite y⟩

theorem deltaMove {a b c d t : K} {u v w z : Triple K} (h : a=b) (g : u=v) :
    delta (a+t*c) (b+t*d) (tadd u t w) (tadd v t z)=t^2*delta c d w z := by
  subst b;subst v;simp only [delta,normD,tadd,minus];grind

theorem zeroSlope {a b : K} (hb : 0≤b) (h : ∀ t : K,0≤t*a+t^2*b) : a=0 := by
  by_cases n : a=0
  · exact n
  let t := -a*(b+1)⁻¹
  have e : t*(b+1)= -a := by
    unfold t;rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind)];grind
  have z : t≠0 := by grind
  have := OrderedRing.sq_pos z
  have := h t
  have k := congrArg (fun s : K => t*s) e
  dsimp only at k;grind
end Stable25
