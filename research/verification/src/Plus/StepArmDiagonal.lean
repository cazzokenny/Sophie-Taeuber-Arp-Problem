import Plus.StepArmUpper
open Poly Peel Junction
open Few (SepX SepY SepZ Part Central)
namespace Arm05
set_option maxHeartbeats 2200000
variable {p q r : Box} {s w h : Int} {k : Nat}


theorem Size.noSplit (d : Size s k w h) (o : w≤h) {t a : Int}
    (m0 : w<t) (v : t<h) (l : 0<a) (b : (k:Int)*(w*(2*t-w))=6*s^2)
    (c : (k:Int)*(a*(2*h-2*t+a))=6*s^2) : False := by
  have m1 := d.big
  have z0 := Int.mul_pos (Int.mul_pos (show (0:Int)<k by omega) d.wide)
    (show 0<t-w by omega)
  obtain ⟨x,y⟩ := d.ordered o (by grind)
  have sp := d.pos
  have e : 6*t=3*w+2*h := by
    have z := congrArg (fun i : Int => i*(2*t-w)) x
    dsimp only at z
    exact Int.eq_of_mul_eq_mul_left (show 3*h≠0 by omega) (by grind)
  have r : 2*(k:Int)*3*(h-t+w)=(27+4*(k:Int))*s := by
    have g := congrArg (fun j : Int => (k:Int)*j) e
    dsimp only at g;grind
  have C := d.mass
  have j : (k:Int)*((h-t+w)^2-(h-t+a)^2)=6*s^2 := by grind
  let u := ((h-t+w:Int):Rat)/s
  let z := ((h-t+a:Int):Rat)/s
  have m := castPos d.pos
  have U : u*s=((h-t+w:Int):Rat) := Rat.div_mul_cancel (by grind)
  have Z : z*s=((h-t+a:Int):Rat) := Rat.div_mul_cancel (by grind)
  have R := congrArg (fun y : Int => (y:Rat)) r
  have J := congrArg (fun y : Int => (y:Rat)) j
  simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_sub,Rat.intCast_add,
    Rat.intCast_ofNat,Rat.intCast_natCast] at R J U Z
  have q := d.big
  apply Trap.baseCut (r:=u) (z:=z) (m:=3) (n:=2) (i:=1) d.prime q
    (by omega) (by decide) (by decide) (by decide)
  · simp only [show ((3:Nat):Rat)=3 by decide,show ((2:Nat):Rat)=2 by decide]
    apply canc m;rw [← U] at R;exact (by grind)
  · have w := castPos (show 0<h-t+a by omega)
    simp only [Rat.intCast_add,Rat.intCast_sub] at w
    exact small m (by grind)
  apply canc (Rat.mul_pos m m)
  norm_cast
  have g := congrArg (fun v : Rat => v^2) U
  have f := congrArg (fun v : Rat => v^2) Z
  dsimp only at g f;grind

theorem Trio.noX (g : Board s k w h p q r) (d : Size s k w h) (o : w≤h)
    (a : p.f≤q.e) (b : p.f≤r.e) (x : q.b≤r.a) : False := by
  obtain ⟨m,v,_,e⟩ := g.low d o a b
  obtain ⟨l,c⟩ := g.upperX d o a b x
  exact d.noSplit o m v l e c

theorem Trio.orderedLow (g : Board s k w h p q r) (d : Size s k w h) (o : w≤h)
    (a : p.f≤q.e) (b : p.f≤r.e) : False := by
  rcases g.cycle.axis with (x|x)|(x|x)|(x|x)
  · exact g.noX d o a b x
  · exact g.rev.noX d o b a x
  · exact g.upperY d o a b x
  · exact g.rev.upperY d o b a x
  · exact g.onTop a b x
  exact g.rev.onTop b a x

theorem Trio.noLow (g : Board s k w h p q r) (d : Size s k w h) (a : p.f≤q.e)
    (b : p.f≤r.e) : False := by
  rcases Int.le_total w h with o|o
  · exact g.orderedLow d o a b
  exact g.mirror.orderedLow d.mirror o a b

theorem Trio.zz (g : Board s k w h p q r) (d : Size s k w h)
    (a : SepZ p q) (b : SepZ p r) : False := by
  have y := g.first.1;unfold Box.ok at y
  rcases a with a|a <;> rcases b with b|b
  · exact g.noLow d a b
  · exact g.cycle.cycle.noLow d b (by omega)
  · exact g.swap.noLow d a (by omega)
  apply g.half.noLow d <;> simp only [Arm05.half,move,turn] <;> omega

end Arm05
