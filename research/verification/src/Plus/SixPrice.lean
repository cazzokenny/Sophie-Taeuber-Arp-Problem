import Plus.SixGap
open Poly Few Mixed
namespace SixTiles
open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance cost)
set_option maxHeartbeats 3500000

theorem price {h l : Six Co} {s : Int} {a : Box}
    (g : Tile s a) (v : valid (balance h l)=true) {t : Rat} (u : UnitI t) :
    form (ev h t) (support a) ≤ dot (ev l t) (support a)+s*val t (cost h l) := by
  have w : below (support a) ⟨s,s,s,s,s,s⟩ := by
    have o := g.inside
    simp only [below,support,←Rat.intCast_neg,Rat.intCast_le_intCast]
    omega
  have r := monotone (validAt v u) w
  have i : form (ev h t) (support a) =
      dot (ev l t) (support a)+dot (ev (balance h l) t) (support a) := by
    unfold form
    rw [←lenVal]
    simp only [dot,balance,ev,vd]
    grind
  rw [i,cost,perVal]
  generalize ev (balance h l) t = y at r ⊢
  simp only [dot,sum] at r ⊢
  grind


def total (a b c d e f : Co) := plus (plus (plus (plus (plus a b) c) d) e) f
theorem budget {a b c d e f : Co} {B : Int} (g : same (total a b c d e f) [6*B]=true)
    (t : Rat) : val t a+val t b+val t c+val t d+val t e+val t f=6*(B:Rat) := by
  have z := sameVal g t
  simp only [total,vp,vs,Rat.intCast_mul,Rat.intCast_ofNat] at z;exact z

theorem paid {s B a b c d e f i j k l m n r u v w x h : Rat}
    (p0 : a≤i+s*r) (p1 : b≤j+s*u) (p2 : c≤k+s*v) (p3 : d≤l+s*w) (p4 : e≤m+s*x)
    (p5 : f≤n+s*h) (y : r+u+v+w+x+h=6*B) (z : i+j+k+l+m+n≤0) :
    a-s*B+(b-s*B)+(c-s*B)+(d-s*B)+(e-s*B)+(f-s*B)≤0 := by
  have := congrArg (fun t : Rat => s*t) y
  dsimp only at this;grind

theorem smallSix {p : Co} {a b c d e f : Rat → Rat}
    (ha : Small p (fun t => -a t)) (hb : Small p (fun t => -b t))
    (hc : Small p (fun t => -c t)) (hd : Small p (fun t => -d t))
    (he : Small p (fun t => -e t)) (hf : Small p (fun t => -f t))
    (s : ∀ t,UnitI t → a t+b t+c t+d t+e t+f t≤0) :
    Small p a ∧ Small p b ∧ Small p c ∧ Small p d ∧ Small p e ∧ Small p f := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply ((((hb.add hc).add hd).add he).add hf).less;intro t u;have := s t u;grind
  · apply ((((ha.add hc).add hd).add he).add hf).less;intro t u;have := s t u;grind
  · apply ((((ha.add hb).add hd).add he).add hf).less;intro t u;have := s t u;grind
  · apply ((((ha.add hb).add hc).add he).add hf).less;intro t u;have := s t u;grind
  · apply ((((ha.add hb).add hc).add hd).add hf).less;intro t u;have := s t u;grind
  · apply ((((ha.add hb).add hc).add hd).add he).less;intro t u;have := s t u;grind
end SixTiles
