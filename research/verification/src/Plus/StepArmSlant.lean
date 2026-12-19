import Plus.StepArmRepeat
open Poly Peel Junction
open Few (SepX SepY SepZ Part Central)
namespace Arm05
set_option maxHeartbeats 2200000
variable {p q r : Box} {s w h : Int} {k : Nat}


open HalfNet
variable {t : Int} {ps : List Box} {n : Nat}

theorem rotated (G : Part s k (tile w h 0) ps) :
    Part s k (tile w h 0) (ps.map (half w h)) := by
  have a := moved (act invertAction (Few.shift w h)) G
  change Part s k (half w h (tile w h 0)) (ps.map (half w h)) at a
  rwa [show half w h (tile w h 0)=tile w h 0 by
    simp only [half,turn,move,tile,Box.mk.injEq];omega] at a

theorem Along.rot (e : Along ps t) (w h : Int) :
    Along (ps.map (half w h)) (w+h-t) := by
  intro p m
  obtain ⟨a,v,rfl⟩ := List.mem_map.mp m
  have := e a v
  simp only [half,move,turn];omega

theorem aligned (d : Rigid s k n w h) (hp : IsPrime k) (l : 11≤k) (z : 0<s)
    (o : w≤h) (a : 0<t) (c : 2*t≤w+h) (G : Part s k (tile w h 0) ps)
    (N : ps.length=n) (e : Along ps t) : False := by
  have bar : Bar s k n w h := ⟨ps,G,N⟩
  obtain ⟨xs,x,b⟩ := belowCap G e a (by omega)
  obtain ⟨v,f,rfl,y⟩ := centered d hp l z o a c bar b
  have T := rotated G
  have u := e.rot w h
  rw [show w+h-t=t by omega] at u
  obtain ⟨ys,r,j⟩ := belowCap T u a (by omega)
  obtain ⟨_,_,_,Y⟩ := centered d hp l z o a c bar j
  have m := (bar.data z (by omega)).2.2.2.2
  norm_cast at m
  obtain ⟨k1,w1,h1⟩ := repeated v f m d hp z l b y
  obtain ⟨k2,w2,h2⟩ := repeated v f m d hp z l j Y
  rw [show k2=k1 by omega] at h2
  obtain ⟨p,L,P⟩ := List.mem_map.mp (r.subset h2)
  have A := x.subset h1
  have Q : p≠tile w k1 0 := by
    intro t0
    have q := G.valid
    rw [t0] at P
    simp only [half,tile,move,turn,Box.mk.injEq,Box.ok] at P q;omega
  have C : Cong p (half w h p) :=
    .trans (.turn _) (.trans (.turn _) (.trans (.turn _) (.move _ _ _)))
  rw [P] at C
  exact noncongruent G L A Q C

theorem orderedSlant (d : Rigid s k n w h) (hp : IsPrime k) (l : 11≤k) (z : 0<s)
    (o : w≤h) (G : Part s k (tile w h 0) ps) (N : ps.length=n) (e : Slant ps w h) : False := by
  obtain ⟨t,a,b,u⟩ := e
  by_cases c : 2*t≤w+h
  · exact aligned d hp l z o a c G N u
  exact aligned d hp l z o (by omega) (by omega) (rotated G) (by simpa) (u.rot w h)

theorem Rigid.noSlant (d : Rigid s k n w h) (hp : IsPrime k) (l : 11≤k) (z : 0<s)
    (G : Part s k (tile w h 0) ps) (N : ps.length=n) : ¬Slant ps w h := by
  intro e
  rcases Int.le_total w h with o|o
  · exact orderedSlant d hp l z o G N e
  have f := moved Few.reflect G
  rw [show Poly.mirror (tile w h 0)=tile h w 0 by simp [Poly.mirror,tile,Int.add_comm]] at f
  apply orderedSlant d.swap hp l z o f (by simpa)
  obtain ⟨t,a,b,u⟩ := e
  refine ⟨t,a,by omega,?_⟩
  intro p m;obtain ⟨r,i,rfl⟩ := List.mem_map.mp m
  exact u r i
#print axioms Rigid.noSlant

end Arm05
