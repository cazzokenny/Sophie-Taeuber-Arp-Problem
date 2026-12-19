import Plus.SmallJoint
open Poly Junction Peel
namespace Few
set_option maxHeartbeats 1650000
variable {p q r : Box} {s : Int}

theorem Trio.impossible (g : Board s p q r) (x : q.b≤p.a) (y : p.d≤r.c)
    (z : SepZ q r) (l : p.a+p.d≤s) : False := by
  have f := g.rightBox x y z
  have b := g.leftTrap x y z l
  have E : 3*p.a^2*(s-p.a)=s^2*(2*s-4*p.a) := by
    have h := congrArg (fun i : Int => p.a*i) f
    have j := congrArg (fun i : Int => (s-p.a)*i) b
    dsimp only at h j;grind
  obtain ⟨u,v,_⟩ := g.joined x y z
  have m := castPos g.pos
  let a := (p.a:Rat)/s
  have h : a*s=p.a := Rat.div_mul_cancel (by grind)
  have e := congrArg (fun i : Int => (i:Rat)) E
  simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_sub,Rat.intCast_ofNat,←h] at e
  have U := castPos u
  have V := Rat.intCast_lt_intCast.mpr v
  obtain ⟨k,t,w,_⟩ := Trap.denominator (x:=a) (k:=3) (m:=1) (i:=-4) (j:=2)
    (small m (by grind)) (small m (by grind))
    (primeFree (by constructor;decide;intro a h k;rw [show a=2 by omega];decide))
    (by apply canc (Rat.mul_pos m (Rat.mul_pos m m))
        simp only [Rat.natCast_ofNat,Rat.intCast_neg,Rat.intCast_ofNat];grind)
  omega

theorem Trio.xright (g : Board s p q r) (x : q.b≤p.a) (y : SepY p r) (z : SepZ q r) : False := by
  rcases y with t|t
  · by_cases f : p.a+p.d≤s
    · exact g.impossible x t z f
    apply g.half.mirror.rev.impossible
    all_goals simp only [Few.half,turn,move,Poly.mirror,SepZ] at *;omega
  exact g.wrong x t z

theorem Trio.xyz (g : Board s p q r) (x : SepX p q) (y : SepY p r) (z : SepZ q r) : False := by
  rcases x with t|t
  · apply g.half.xright
    all_goals simp only [Few.half,turn,move,SepY,SepZ] at *;omega
  exact g.xright t y z

theorem Trio.withX (g : Board s p q r) (x : SepX p q) : False := by
  have w : SepX q p := by unfold SepX at *;omega
  rcases g.rev.axis with y|y|y
  · exact g.xx x y
  · rcases g.cycle.axis with z|z|z
    · exact g.swap.xx w z
    · exact g.cycle.cycle.yy (by unfold SepY at *;omega) (by unfold SepY at *;omega)
    exact g.xyz x y z
  rcases g.cycle.axis with z|z|z
  · exact g.swap.xx w z
  · exact g.swap.xyz w z y
  exact g.cycle.cycle.zz (by unfold SepZ at *;omega) (by unfold SepZ at *;omega)

theorem noThree (s : Int) : ¬Three s (tile s s 0) := by
  rintro ⟨p,q,r,g⟩
  rcases g.axis with x|x|x
  · exact g.withX x
  · exact g.mirror.withX x
  rcases g.rev.axis with y|y|y
  · exact g.rev.withX y
  · exact g.rev.mirror.withX y
  exact g.zz x y
#print axioms noThree
end Few
