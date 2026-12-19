import Plus.StepSelArchField
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000


variable {K R S : Type} [Field K] [Domain K] [CommRing R] [CommRing S] {A B X Y : R}

def Roots.map (j : Hom R S) (w : Roots A B X Y) :
    Roots (j.f A) (j.f B) (j.f X) (j.f Y) where
  r := j.f w.r
  s := j.f w.s
  t := j.f w.t
  first := by rw [←j.mul,w.first]
  mid := by rw [←j.mul,w.mid,j.add]
  last := by rw [←j.mul,w.last,j.add]
  prod := by rw [←j.mul,←j.mul,w.prod]

def Half.map (j : Hom R S) (w : Half A B X Y) :
    Half (j.f A) (j.f B) (j.f X) (j.f Y) where
  U := j.f w.U
  V := j.f w.V
  m := j.f w.m
  live := j.unit w.live
  curve := by
    have e := congrArg j.f w.curve
    simp only [j.add,j.mul] at e;exact e
  tangent := by
    have e := congrArg j.f w.tangent
    have t : j.f 2=2 := by rw [show (2:R)=1+1 by grind,j.add,j.one];grind
    simp only [j.add,j.mul,t] at e;exact e
  horiz := by
    have e := congrArg j.f w.horiz
    have t : j.f 2=2 := by rw [show (2:R)=1+1 by grind,j.add,j.one];grind
    simp only [j.add,j.mul,t] at e;exact e
  vert := by
    have e := congrArg j.f w.vert
    simp only [j.sub,j.mul] at e;exact e

theorem FinitePt.natural {E : Curve K} (v : FinitePt E) (i : Hom K R)
    (j : Hom R S) {g : Hom v.tags.B R} {h : v.Over i} (e : v.Graph i g h) :
    v.Graph (j.after i) (j.after g) (h.map j) := by
  obtain ⟨p,w,rfl,a,b⟩ := e
  refine ⟨fun z => congrArg j.f (p z),w.map j,?_,?_,?_⟩
  · apply Half.ext <;> simp only [Half.map,Roots.map,Roots.half,Roots.v,Roots.u,
      Roots.slope,j.add,j.mul]
  · change (w.map j).α v.mode=j.f (g.f v.tags.X)
    rw [←a];cases v.mode <;> simp only [Roots.map,Roots.α,j.mul]
  change (w.map j).β v.mode=j.f (g.f v.tags.Y)
  rw [←b];cases v.mode <;> simp only [Roots.map,Roots.β,j.mul]

#print axioms FinitePt.natural
end Sel05
