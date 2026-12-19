import Plus.RayGlue
open Poly Junction Peel Few
namespace HalfNet
set_option maxHeartbeats 1800000
variable {s x y : Int} {k : Nat} {ps qs rs : List Box} {r q : Box} {v : V}

def yA (s : Int) (v : V) : Box :=
  ⟨max (-s) (v.z-s),min s (s-v.y),v.y,s,v.z,s⟩
def yB (s : Int) (v : V) : Box :=
  ⟨v.x,s,-s,v.y,max (-s) (v.x-s),min s (s+v.y)⟩
def yC (s : Int) (v : V) : Box :=
  ⟨-s,v.x,max (-s) (-s-v.x),min s (v.z+s),-s,v.z⟩

theorem cutBoxes (a : inside s v.x v.y) :
    (yA s v).ok ∧ (yB s v).ok ∧ (yC s v).ok ∧
    sectors s v.x v.y (yA s v) (yB s v) (yC s v) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [inside,yA,Box.ok,V.z] at *;omega
  · simp only [inside,yB,Box.ok] at *;omega
  · simp only [inside,yC,Box.ok,V.z] at *;omega
  intro t;have := t.low;have := t.high
  simp only [inside,yA,yB,yC,hex,Box.has,V.z] at *;omega

theorem separateLists (g : Part s k (hex s) ps) (pq : qs.Sublist ps) (pr : rs.Sublist ps)
    (a : Part s k q qs) (b : Part s k r rs)
    (h : q.d≤r.c ∨ q.b≤r.a ∨ q.f≤r.e) : Apart qs rs := by
  intro p m u n
  apply noncongruent g (pq.subset m) (pr.subset n)
  intro t;subst u
  have := coordinates (a.ok p m) (subset a m)
  have := coordinates (b.ok p n) (subset b n)
  have := a.ok _ m;unfold Box.ok at *;omega

theorem partOfY (g : Part s k (hex s) ps) (a : inside s v.x v.y)
    (h : full ps v) :
    (∃ l, l.Sublist ps ∧ Part s k (yA s v) l) ∧
    (∃ l, l.Sublist ps ∧ Part s k (yB s v) l) ∧
    (∃ l, l.Sublist ps ∧ Part s k (yC s v) l) := by
  obtain ⟨aa,bb,cc,f⟩ := cutBoxes a
  have o (p : Box) (u : p∈ps) :=
    sector (g.ok p u) (h.1 _ u) (h.2.1 _ u) (h.2.2 _ u)
  refine ⟨subregion g aa (fun t z => ((f t).1.mp z).1) ?_,
    subregion g bb (fun t z => ((f t).2.1.mp z).1) ?_,
    subregion g cc (fun t z => ((f t).2.2.mp z).1) ?_⟩
  all_goals
    intro p l t u ht hu w
    have := o p l
    have := subset g l u hu
    have := f t;have := f u
    have := t.low;have := t.high
    simp only [Box.has,leftOf,upper,lower,V.z] at *
    grind

theorem noFull (g : Part s k (hex s) ps) (l : 0<k) (u : k≤9)
    (a : inside s v.x v.y) (h : full ps v) : False := by
  obtain ⟨⟨xs,sx,X⟩,⟨ys,sy,Y⟩,⟨zs,sz,Z⟩⟩ := partOfY g a h
  have ab := separateLists g sy sx Y X (.inl (by simp [yA,yB]))
  have bc := separateLists g sz sy Z Y (.inr (.inl (by simp [yB,yC])))
  have ca := separateLists g sz sx Z X (.inr (.inr (by simp [yC,yA])))
  exact Few.noY X Y Z (fun p r q t e => ab q t p r e.symm)
    (fun p r q t e => bc q t p r e.symm) ca
    (by unfold inside at a;omega) l u a (.inl (cutBoxes a).2.2.2)
end HalfNet
