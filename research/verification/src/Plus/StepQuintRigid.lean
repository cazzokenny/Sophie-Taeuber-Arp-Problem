import Plus.StepQuintBound
import Plus.StepQuintNames
import Plus.SixRigid
open Poly Junction Peel Few HalfNet Mixed
namespace Quint05
set_option maxHeartbeats 5000000
variable {s : Int} {a b c d e p q : Box}

theorem flat {H v : Six Rat} {s D : Rat}
    (a : 17*area H=6*D^2) (b : 17*area v=6*s^2) (c : 17*form H v=6*D*s) :
    kernel (minus s D H v) := by
  have h := key H v
  have u0 := congrArg (fun z : Rat => sum v^2*z) a
  have u1 := congrArg (fun z : Rat => sum H^2*z) b
  have u2 := congrArg (fun z : Rat => sum H*sum v*z) c
  dsimp only at u0 u1 u2
  have t : (s*sum H-D*sum v)^2=0 := by
    have := Lean.Grind.OrderedRing.sq_nonneg (a:=s*sum H-D*sum v)
    have w : (s*sum H-D*sum v)^2 ≤ 0 := by grind
    exact Rat.le_antisymm w this
  have u : s*sum H-D*sum v=0 := by
    have q := Rat.mul_eq_zero.mp (show (s*sum H-D*sum v)*(s*sum H-D*sum v)=0 by grind)
    grind
  apply zeroCase
  · rw [sumMinus,u]
  rw [polarized]
  have s0 := congrArg (fun z : Rat => s^2*z) a
  have s1 := congrArg (fun z : Rat => D^2*z) b
  have s2 := congrArg (fun z : Rat => D*s*z) c
  dsimp only at s0 s1 s2
  grind
def charge (p : Box) (a b c d e f : Int) :=
   a*p.b + b*p.f + c*p.d - d*p.a - e*p.e - f*p.c

theorem rigidity {s : Int} {p q : Box} (u : Tile s p) (z : Tile s q)
    (a b c d e f D : Int) (d0 : 0<D) (x : a+b=d+e ∧ b+c=e+f) (r : 17*size b c d e f=6*D^2)
    (w : 17*charge p a b c d e f=6*D*s) (y : 17*charge q a b c d e f=6*D*s) : Cong p q := by
  have ca : (a:Rat)+b=(d:Rat)+e := by
    simp only [←Rat.intCast_add,Rat.intCast_inj];omega
  have cb : (b:Rat)+c=(e:Rat)+f := by
    simp only [←Rat.intCast_add,Rat.intCast_inj];omega
  have cs : C (model b c d e) = ⟨a,b,c,d,e,f⟩ := by
    simp only [model,C,Six.mk.injEq];grind
  have ar : 17*area (model b c d e)=6*(D:Rat)^2 := by
    have rr := congrArg (fun x : Int => (x:Rat)) r
    simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat] at rr
    rw [←rr]
    unfold area form;rw [cs]
    simp only [model,dot,size,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul];grind
  have rel : ∀ t : Box, Tile s t → 17*charge t a b c d e f=6*D*s →
      kernel (minus (s:Rat) (D:Rat) (model b c d e) (support t)) := by
    intro t v m
    apply flat ar
    · have rr := congrArg (fun x : Int => (x:Rat)) v.area
      simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat] at rr
      rw [areaEq,rr]
    unfold form;rw [cs]
    have k := congrArg (fun x : Int => (x:Rat)) m
    simp only [charge,dot,support,Rat.intCast_sub,Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat] at *
    grind
  exact SixTiles.congruentOf (SixTiles.sameShape (Rat.intCast_pos.mpr d0) (rel p u w) (rel q z y))

theorem Table.distinct {s : Int} {a b c d e : Box} (g : Table s a b c d e) :
    ¬Cong a b := (List.pairwise_cons.mp g.part.unique).1 b (by simp)

theorem congrFlip (s : Int) (p : Box) : Cong p (flipBox s p) :=
  (((Cong.turn p).trans (Cong.turn (turn p))).trans (Cong.turn (turn (turn p)))).trans
    (Cong.move _ (span s) s)

end Quint05
