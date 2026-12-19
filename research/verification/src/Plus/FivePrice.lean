import Plus.FiveCheck
open Poly Few Mixed
namespace Five
set_option maxHeartbeats 2000000
def balance (h l : Six Co) : Six Co := let z := len h
  ⟨diff z.a l.a,diff z.b l.b,diff z.c l.c,diff z.d l.d,diff z.e l.e,diff z.f l.f⟩
def valid (z : Six Co) :=
  good z.a && good z.b && good z.c && good z.d && good z.e && good z.f
def cost (h l : Six Co) := per (balance h l)
theorem validAt {z : Six Co} (h : valid z=true) {t : Rat} (u : UnitI t) :
    sides (ev z t) := by
  simp only [valid,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := h
  exact ⟨goodVal a t u,goodVal b t u,goodVal c t u,goodVal d t u,goodVal e t u,goodVal f t u⟩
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

def total (a b c d e : Co) := plus (plus (plus (plus a b) c) d) e
theorem budget {a b c d e : Co} {B : Int} (g : same (total a b c d e) [6*B]=true)
    (t : Rat) : val t a+val t b+val t c+val t d+val t e=6*(B:Rat) := by
  have z := sameVal g t
  simp only [total,vp,vs,Rat.intCast_mul,Rat.intCast_ofNat] at z;exact z

theorem paid {s B a b c d e i j k l m r u v w x : Rat}
    (p0 : a≤i+s*r) (p1 : b≤j+s*u) (p2 : c≤k+s*v) (p3 : d≤l+s*w) (p4 : e≤m+s*x)
    (y : r+u+v+w+x=6*B) (z : i+j+k+l+m≤0) :
    5*a-6*s*B+(5*b-6*s*B)+(5*c-6*s*B)+(5*d-6*s*B)+(5*e-6*s*B)≤0 := by
  have := congrArg (fun t : Rat => s*t) y
  dsimp only at this;grind
end Five
