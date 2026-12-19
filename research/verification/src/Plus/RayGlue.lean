import Plus.RayHorizontal
import Plus.RayVertical
open Poly Junction Peel Few
namespace HalfNet
set_option maxHeartbeats 1700000
variable {s t : Int} {m k : Nat} {ps qs : List Box} {p r : Box}

theorem halfResult (g : Half s m ps) : required s m ps := by
  rcases classify g.board g.nontrivial with h|⟨v,a,h⟩|⟨v,w,d,h⟩
  · exact g.chord h
  · exact g.fromStar a h
  exfalso
  cases d
  · exact g.noEast h
  · exact g.noNorth h
  · exact g.mirror.noNorth (reflectL h)
  · exact g.noEast (HalfNet.flip h)
  · exact g.noNorth (HalfNet.flip h)
  · exact g.mirror.noNorth (reflectL (HalfNet.flip h))

def up (s t : Int) : Box := ⟨-s,s-t,t,s,t-s,s⟩
def down (s : Int) : Box := ⟨-s,s,-s,0,-s,s⟩
def invert (p : Box) := turn (turn (turn p))
theorem invertAction : Action invert := by
  have z := act (act rotate rotate) rotate
  exact z

theorem oneSide (g : Part s (2*m) r qs) (a : 0<s) (l : 2≤m) (u : m≤4)
    {f : Box → Box} (w : Action f) (e : f r=U s) :
    required s m qs := by
  have h := moved w g
  rw [e] at h
  obtain ⟨j,d,p,t,b⟩ := halfResult ⟨a,l,u,h⟩
  obtain ⟨q,y,rfl⟩ := List.mem_map.mp t
  exact ⟨j,d,q,y,(w.iso q).trans b⟩

theorem bothSides (g : Part s (2*m) (hex s) ps) (a : 0<s) (l : 2≤m) (u : m≤4)
    (top : ∃ xs, xs.Sublist ps ∧ Part s (2*m) (up s 0) xs)
    (bot : ∃ ys, ys.Sublist ps ∧ Part s (2*m) (down s) ys) : False := by
  obtain ⟨xs,sx,x⟩ := top
  obtain ⟨ys,sy,y⟩ := bot
  obtain ⟨i,ei,p,hp,cp⟩ := oneSide x a l u (Few.shift s 0)
    (by simp only [move,up,U,Box.mk.injEq];grind)
  obtain ⟨j,ej,q,hq,cq⟩ := oneSide y a l u (act invertAction (Few.shift s 0))
    (by simp only [move,invert,turn,down,U,Box.mk.injEq];grind)
  have eq : i=j := Int.eq_of_mul_eq_mul_left (show 2*(m:Int)≠0 by omega) (ei.trans ej.symm)
  subst j
  apply noncongruent g (sx.subset hp) (sy.subset hq) _ (cp.trans cq.symm)
  intro e;subst q
  have := coordinates (x.ok _ hp) (subset x hp)
  have := coordinates (y.ok _ hq) (subset y hq)
  have := x.ok _ hp
  simp only [up,down,Box.ok] at *;omega

theorem splitAt (g : Part s k (hex s) ps) (l : 3≤k) (u : k≤9)
    (a : 0≤t) (b : t<s) (h : ∀ p∈ps,t≤p.c ∨ p.d≤t) : False := by
  have side (q : Cell) : (up s t).has q ↔ (hex s).has q ∧ t≤test .yp q := by
    have := q.low;have := q.high
    simp only [up,hex,test,Box.has];omega
  have top := subregion g (q:=up s t) (by simp only [up,Box.ok];omega)
    (fun q f => ((side q).mp f).1) (by
      intro p w v z x y r
      apply (side z).mpr
      refine ⟨subset g w z y,?_⟩
      have := ((side v).mp r).2
      have := h _ w
      simp only [Box.has,test] at *;omega)
  obtain ⟨xs,sx,x⟩ := top
  obtain ⟨rfl,⟨m,rfl⟩⟩ := Few.centralLine .yp (by omega : 0<k) (by omega) a b
    ⟨x.valid,_,x.weightOf⟩ side
  apply bothSides g b (by omega) (by omega) ⟨xs,sx,x⟩
  apply subregion g
  · simp only [down,Box.ok];omega
  · intro z;simp only [down,hex,Box.has];omega
  intro p w v z x y r
  have := subset g w z y
  have := h _ w
  simp only [hex,Box.has,down] at *;omega
#print axioms halfResult
#print axioms splitAt
end HalfNet
