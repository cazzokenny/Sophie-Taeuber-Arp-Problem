import Plus.Work69Arc
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Rim69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

variable {a : Int}

/-- A starting cut, followed by a cut in each of three disjoint
open arcs. A vertex at the common end of two arcs counts in neither. -/
theorem around (u : 7≤k) (g : Dissection s k ps) (l : 0≤a) (t : a<s)
    (e : Tip s ps ⟨a,-s⟩) : Four s ps := by
  obtain ⟨x,X,i⟩ := onArc u g l t
  have f := Floor69.turnedPerfect (Floor69.turnedPerfect g)
  obtain ⟨y,Y,j⟩ := onArc u f l t
  obtain ⟨z,Z,h⟩ := onArc u (Floor69.turnedPerfect (Floor69.turnedPerfect f)) l t
  refine ⟨_,_,_,_,e,endpoint X i,(endpoint Y j).undo.undo,(endpoint Z h).undo.undo.undo.undo,
    ?_,?_,?_,?_,?_,?_⟩
  all_goals
    intro eq
    have a1 := congrArg V.x eq
    have a2 := congrArg V.y eq
    simp only [arc,undo,V.z] at X Y Z a1 a2
    omega

theorem fourTips (u : 7≤k) (g : Dissection s k ps) : Four s ps := by
  obtain ⟨v,t,h⟩ := onArc u g (Int.le_refl 0) g.side
  have e := endpoint t h
  rcases t with ⟨b,l,r⟩|⟨b,l,r⟩|⟨_,l,r⟩
  · have eq : (⟨v.x,-s⟩ : V)=v := by rw [←b]
    exact around u g (Int.le_of_lt l) r (eq.symm ▸ e)
  · have f := rotateTip.mp (rotateTip.mp (rotateTip.mp (rotateTip.mp (rotateTip.mp e))))
    have eq : spin (spin (spin (spin (spin v))))=⟨s+v.y,-s⟩ := by
      cases v;simp only [spin,V.mk.injEq] at *;omega
    rw [eq] at f
    have y := Floor69.turnedPerfect (Floor69.turnedPerfect g)
    have a := Floor69.turnedPerfect (Floor69.turnedPerfect (Floor69.turnedPerfect y))
    have w := around u a (by omega : 0≤s+v.y) (by omega) f
    exact w.undo.undo.undo.undo.undo
  omega

#print axioms fourTips

end Rim69
