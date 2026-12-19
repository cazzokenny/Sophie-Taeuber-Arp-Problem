import Pattern3x000
open Sparse97
namespace Pack104.Worked
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

/- A separate derivation for the three-variable system shared by
390 keys. It bypasses the packed elimination plan entirely. -/
theorem quadratic (v : Rat) : 8*v*v+3*v-3≠0 := by
  intro h
  apply Prime98.impossible (l:=[-3,3,8]) (p:=11) (by decide +kernel) v
  simp only [Five.val,Rat.intCast_neg,Rat.intCast_ofNat]
  grind

theorem quartic (v : Rat) :
    64*v^4-256*v^3-96*v^2+96*v-9≠0 := by
  intro h
  apply Prime98.impossible (l:=[-9,96,-96,-256,64]) (p:=11) (by decide +kernel) v
  simp only [Five.val,Rat.intCast_neg,Rat.intCast_ofNat]
  grind

/-- The eliminant in the independent plan is the product of the two
branch polynomials, in the original coordinate y. -/
theorem factorization (y : Rat) :
    Five.val y (Prime98.polynomial Pattern3x000.base.factors) =
    (8*(1-y)*(1-y)+3*(1-y)-3) *
    (64*(1-y)^4-256*(1-y)^3-96*(1-y)^2+96*(1-y)-9) := by
  have eq : Prime98.polynomial Pattern3x000.base.factors =
      [-1608,8683,-17000,13984,-3328,-1216,512] := by decide +kernel
  rw [eq]
  simp only [Five.val,Rat.intCast_neg,Rat.intCast_ofNat]
  grind

theorem eliminant (y : Rat) :
    Five.val y (Prime98.polynomial Pattern3x000.base.factors) ≠ 0 := by
  rw [factorization]
  exact fun h => (Rat.mul_eq_zero.mp h).elim (quadratic (1-y)) (quartic (1-y))

theorem splitCases (u v z : Rat) (p : 8*u*(u+z)=3) (q : 8*v*(v-z)=3)
    (r : 4*(u*u+v*v+2*(u-2)*z)=9) : False := by
  have s : (u+v)*(u-v+z)=0 := by grind
  rcases Rat.mul_eq_zero.mp s with h|h
  · have a : u= -v := by grind
    subst u
    have w : 8*z= -3 := by grind
    exact quadratic v (by grind)
  · have a : z=v-u := by grind
    subst z
    have w : 8*u*v=3 := by grind
    have b : 2*v*v-2*u*u+8*u-8*v-3=0 := by grind
    apply quartic v
    have d := congrArg (fun t : Rat => t*(32*v*v)) b
    have e := congrArg (fun t : Rat => t*t) w
    have g := congrArg (fun t : Rat => 32*v*t) w
    dsimp only at d e g
    grind

theorem original (x y z : Rat)
    (p : 16*y*y+16*y*z-32*y-16*z+10=0)
    (q : 16*x*x+16*x*z+32*x+16*z+10=0)
    (r : -8*x*x-16*x*z-16*x-8*y*y+16*y+16*z+2=0) : False :=
  splitCases (x+1) (1-y) z (by grind) (by grind) (by grind)

theorem direct : Excludes Pattern3x000.base := by
  intro x _ h
  simp only [zeroAt,Entry.P,Pattern3x000.base,rows,List.forall_mem_map,quadVal,
    List.forall_mem_cons,List.not_mem_nil] at h
  simp only [variables,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    triangle,scalar,List.zipWith_cons_cons,List.zipWith_nil_left,List.sum_cons,List.sum_nil,
    Rat.intCast_ofNat,Rat.intCast_neg] at h
  exact original (x 0) (x 1) (x 2) (by grind) (by grind) (by grind)

open Pattern3x000

theorem directAll : Verified Pattern3x000.targets := by
  unfold Pattern3x000.targets
  exact Pack104.append
    (Pack104.append (family direct (l:=batch0) (by decide +kernel))
      (Pack104.append (family direct (l:=batch1) (by decide +kernel))
        (family direct (l:=batch2) (by decide +kernel))))
    (Pack104.append (family direct (l:=batch3) (by decide +kernel))
      (Pack104.append (family direct (l:=batch4) (by decide +kernel))
        (family direct (l:=batch5) (by decide +kernel))))

#print axioms direct
#print axioms directAll
end Pack104.Worked
