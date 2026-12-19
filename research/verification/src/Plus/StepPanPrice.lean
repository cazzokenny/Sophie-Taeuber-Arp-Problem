import Plus.StepPanGap
open Poly Junction Peel Few HalfNet Mixed
namespace Pan04
set_option maxHeartbeats 7000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)

def cost (h l : Six Co) : Co := let r := balance h l
  plus (plus (times 20 r.a) (times 20 r.b)) (times 10 r.c)

theorem price {h l : Six Co} {s : Int} {a : Box}
    (g : Tile s a) (v : valid (balance h l)=true) {t : Rat} (u : UnitI t) :
    10*form (ev h t) (support a) ≤ 10*dot (ev l t) (support a)+s*val t (cost h l) := by
  let y : Six Rat := ⟨10*a.b,10*a.f,10*a.d,-(10*a.a),-(10*a.e),-(10*a.c)⟩
  have w : below y ⟨20*(s:Rat),20*(s:Rat),10*(s:Rat),0,0,0⟩ := by
    have o := g.inside
    simp only [below,y,←Rat.intCast_neg,←Rat.intCast_ofNat,←Rat.intCast_mul,Rat.intCast_le_intCast]
    omega
  have r := monotone (validAt v u) w
  have i : form (ev h t) (support a) =
      dot (ev l t) (support a)+dot (ev (balance h l) t) (support a) := by
    unfold form
    rw [←lenVal]
    simp only [dot,Five.balance,ev,vd]
    grind
  have j : val t (cost h l) =
      20*(ev (balance h l) t).a+20*(ev (balance h l) t).b+10*(ev (balance h l) t).c := by
    simp only [cost,vp,vt,ev,Rat.intCast_ofNat]
  rw [i,j]
  generalize ev (balance h l) t = z at r ⊢
  simp only [dot,support,y] at r ⊢
  grind

theorem budget {a b c d e : Co} {B : Int} (g : same (total a b c d e) [30*B]=true)
    (t : Rat) : val t a+val t b+val t c+val t d+val t e=30*(B:Rat) := by
  have z := sameVal g t
  simp only [total,vp,vs,Rat.intCast_mul,Rat.intCast_ofNat] at z;exact z

theorem paid {s B a b c d e i j k l m r u v w x : Rat}
    (p0 : 10*a≤10*i+s*r) (p1 : 10*b≤10*j+s*u) (p2 : 10*c≤10*k+s*v) (p3 : 10*d≤10*l+s*w) (p4 : 10*e≤10*m+s*x)
    (y : r+u+v+w+x=30*B) (z : i+j+k+l+m≤0) :
    10*a-6*s*B+(10*b-6*s*B)+(10*c-6*s*B)+(10*d-6*s*B)+(10*e-6*s*B)≤0 := by
  have := congrArg (fun t : Rat => s*t) y
  dsimp only at this;grind

end Pan04
